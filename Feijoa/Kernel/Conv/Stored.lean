import Feijoa.Kernel.Conv.Core
import Feijoa.Kernel.Question
import Feijoa.Syntax.Trim

/-!
# The memoized comparison of terms (`Feijoa.Kernel.Conv.Stored`)

`convTyWith`, `convTmWith` and `convNeutWith` say what the comparison answers. They ask the same question again
wherever a part occurs again, and two ways of going on after a failure ask it twice at each level, so their time can
double with each definition (#677). `convTy` and `convTm` give the same answers and memoize them in a hash
table (`docs/design/conversion-table.md`, ADR-44).

A step of the comparison (`convTyStep` and the others) does not say where it runs (`Steps`). Here it runs in `Stored`,
which hands the table from each call to the next.
-/

namespace Feijoa.Kernel
open Feijoa.Syntax

/-! ## The table -/

/-- A hash of all of the question. If it left a part out, questions that differ only there would all have to be compared
    at each look-up. Only questions that `trim` found small enough are hashed. -/
def Question.hash : Question → Nat
  | .ty fast Φ Γ A B => (Γ.hash (B.hash (A.hash (Φ.hash (cond fast 1 2))))).finish
  | .tm fast Φ Γ t u A => (Γ.hash (A.hash (u.hash (t.hash (Φ.hash (cond fast 3 4)))))).finish
  | .neut fast Φ Γ t u => (Γ.hash (u.hash (t.hash (Φ.hash (cond fast 5 6))))).finish

/-- How many of `k` nodes are left after the question. -/
def Question.left (k : Nat) : Question → Nat
  | .ty _ Φ Γ A B => Γ.left (B.left (A.left (Φ.left k)))
  | .tm _ Φ Γ t u A => Γ.left (A.left (u.left (t.left (Φ.left k))))
  | .neut _ Φ Γ t u => Γ.left (u.left (t.left (Φ.left k)))

/-- The question without the variables that it doesn't read. `none` if it then has `k` nodes or more. A question about
    neutral terms stays as it is, because its answer is a type in the same variables. -/
def Question.trim (k : Nat) : Question → Option Question
  | .ty (n := n) fast Φ Γ A B =>
      let k := B.left (A.left (Φ.left k))
      if k = 0 then none
      else
        match Γ.trimFast k (A.used 0 n ||| B.used 0 n) with
        | none => none
        | some T => some (.ty fast Φ T.ctx (A.tsubstFast (.pick T.bits)) (B.tsubstFast (.pick T.bits)))
  | .tm (n := n) fast Φ Γ t u A =>
      let k := A.left (u.left (t.left (Φ.left k)))
      if k = 0 then none
      else
        match Γ.trimFast k (t.used 0 n ||| u.used 0 n ||| A.used 0 n) with
        | none => none
        | some T => some (.tm fast Φ T.ctx (t.tsubstFast (.pick T.bits)) (u.tsubstFast (.pick T.bits))
            (A.tsubstFast (.pick T.bits)))
  | .neut fast Φ Γ t u => if (Question.neut fast Φ Γ t u).left k = 0 then none else some (.neut fast Φ Γ t u)

theorem Question.trim_answer {k : Nat} {q q' : Question} (h : q.trim k = some q') : q'.Answer = q.Answer := by
  cases q <;> unfold trim at h <;> dsimp only at h <;> split at h <;> try cases h
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · rfl

/-- Questions with their answers, in a tree that is searched by the binary digits of the hash, the last one first. -/
inductive Answers where
  | none
  | node (hash : Nat) (q : Question) (a : CheckOutcome q.Answer) (even odd : Answers)

namespace Answers

/-- Look `q` up, whose hash is `h`, on the path of the digits of `k`. -/
def find? (h : Nat) (q : Question) : Answers → (k : Nat) → Option (CheckOutcome q.Answer)
  | .none, _ => Option.none
  | .node h' q' a even odd, k =>
      if Nat.beq h' h then
        if e : q' = q then some (e ▸ a)
        else if k % 2 = 0 then even.find? h q (k / 2) else odd.find? h q (k / 2)
      else if k % 2 = 0 then even.find? h q (k / 2) else odd.find? h q (k / 2)

/-- Whether an entry with the hash `h'` is for `q`, whose hash is `h`. It compares the questions only if the hashes agree. -/
def isFor (h : Nat) (q : Question) (h' : Nat) (q' : Question) : Bool :=
  if Nat.beq h' h then if q' = q then true else false else false

/-- Add an answer in the first free place on the path of the digits of `k`. Nothing if `q` has one already. -/
def add (h : Nat) (q : Question) (a : CheckOutcome q.Answer) : Answers → (k : Nat) → Option Answers
  | .none, _ => some (.node h q a .none .none)
  | .node h' q' a' even odd, k =>
      if isFor h q h' q' then Option.none
      else if k % 2 = 0 then (even.add h q a (k / 2)).map fun e => .node h' q' a' e odd
      else (odd.add h q a (k / 2)).map fun o => .node h' q' a' even o

end Answers

/-- What a comparison carries along. -/
structure Table where
  /-- The answers that it kept. -/
  answers : Answers
  /-- How many more answers it finds before it keeps the next one. -/
  wait : Nat
  /-- How many steps it has run. -/
  steps : Nat
  /-- A question is looked up if it has fewer nodes than this. -/
  limit : Nat
  /-- The limit when a question last was too large to keep its answer, which it was time to do. 0 if none was. -/
  large : Nat
  /-- How many answers were not kept because the question had got one while it was answered. -/
  again : Nat

/-- One more step. The limit doubles whenever the steps are four times as many. So a question is found again if the
    steps are many enough for its size, and a look-up does not get much more expensive than a step. -/
def Table.next (T : Table) : Table :=
  let steps := T.steps + 1
  { T with steps, limit := if T.limit * T.limit ≤ 256 * steps then 2 * T.limit else T.limit }

/-- The comparison with a table. -/
def Stored (α : Type) : Type := Table → CheckOutcome α × Table

namespace Stored

instance : Steps Stored where
  give o T := (o, T)
  bind x f T :=
    match x T with
    | (.ok a, T) => f a T
    | (.error e, T) => (.error e, T)
    | (.outOfFuel s, T) => (.outOfFuel s, T)

/-- How many answers a comparison finds before it keeps one. Most comparisons need fewer, and for them the table is
    slower than answering again. -/
def freeAnswers : Nat := 4096

/-- How many answers it finds after it kept one for a question of `m` nodes, until it keeps the next. So all questions
    together take a bounded number of steps for each different one (`Question.stored_steps_le`), and the table has at
    most 16 nodes for each step. -/
def pause (m : Nat) : Nat := 15 + m / 16

def start : Table := ⟨.none, freeAnswers, 0, 2048, 0, 0⟩

/-- Keep `a`, if it is time to and `q` is not too large. -/
def keep (q : Question) (a : CheckOutcome q.Answer) (T : Table) : CheckOutcome q.Answer × Table :=
  match T.wait with
  | wait + 1 => (a, { T with wait })
  | 0 =>
      match e : q.trim T.limit with
      | none => (a, { T with large := T.limit })
      | some q' =>
          let h := q'.hash
          match T.answers.add h q' (q.trim_answer e ▸ a) h with
          | some answers => (a, { T with answers, wait := pause (T.limit - q'.left T.limit) })
          | none => (a, { T with again := T.again + 1 })

/-- The answer that was kept for `q`. No kept question is large, so comparing `q` with one stops soon. -/
def find (q : Question) (T : Table) : Option (CheckOutcome q.Answer) :=
  match T.answers with
  | .none => none
  | answers =>
      match e : q.trim T.limit with
      | none => none
      | some q' =>
          let h := q'.hash
          match answers.find? h q' h with
          | none => none
          | some a => some (q.trim_answer e ▸ a)

/-- Answer `q` by the step `x`, unless its answer is in the table. -/
@[inline] def visit (q : Question) (x : Stored q.Answer) : Stored q.Answer := fun T =>
  match find q T with
  | some a => (a, T)
  | none =>
      match x T.next with
      | (.outOfFuel s, T) => (.outOfFuel s, T)
      | (a, T) => keep q a T

end Stored

/-! ## The comparison -/

variable [cmp : GlueCmp]

mutual
  /-- `convTyWith` with a table. -/
  def convTyStored (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
      Stored Bool :=
    match fuel with
    | 0 => Steps.give (.outOfFuel .conv)
    | fuel + 1 =>
        Stored.visit (.ty tryFast Φ Γ A B) <| convTyStep tryFast fuel S
          (convTyStored tryFast fuel S) (convTyStored false fuel S)
          (convTmStored tryFast fuel S) (convTmStored false fuel S)
          (convNeutStored tryFast fuel S) (convNeutStored false fuel S) Φ Γ A B
  termination_by structural fuel

  /-- `convTmWith` with a table. -/
  def convTmStored (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
      (A : Ty d n) : Stored Bool :=
    match fuel with
    | 0 => Steps.give (.outOfFuel .conv)
    | fuel + 1 =>
        Stored.visit (.tm tryFast Φ Γ t u A) <| convTmStep tryFast fuel S
          (convTmStored tryFast fuel S) (convTmStored false fuel S)
          (convNeutStored tryFast fuel S) (convNeutStored false fuel S) Φ Γ t u A
  termination_by structural fuel

  /-- `convNeutWith` with a table. -/
  def convNeutStored (tryFast : Bool) (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
      Stored (Option (Ty d n)) :=
    match fuel with
    | 0 => Steps.give (.outOfFuel .conv)
    | fuel + 1 =>
        Stored.visit (.neut tryFast Φ Γ t u) <| convNeutStep fuel S
          (convTyStored tryFast fuel S) (convTmStored tryFast fuel S) (convNeutStored tryFast fuel S) Φ Γ t u
  termination_by structural fuel
end

/-- Answer `q` without a table. -/
def Question.direct (fuel : Nat) (S : Sig) : (q : Question) → CheckOutcome q.Answer
  | .ty fast Φ Γ A B => convTyWith fast fuel S Φ Γ A B
  | .tm fast Φ Γ t u A => convTmWith fast fuel S Φ Γ t u A
  | .neut fast Φ Γ t u => convNeutWith fast fuel S Φ Γ t u

/-- Answer `q` with a table. -/
def Question.stored (fuel : Nat) (S : Sig) : (q : Question) → Stored q.Answer
  | .ty fast Φ Γ A B => convTyStored fast fuel S Φ Γ A B
  | .tm fast Φ Γ t u A => convTmStored fast fuel S Φ Γ t u A
  | .neut fast Φ Γ t u => convNeutStored fast fuel S Φ Γ t u

/-- Whether to use the table. The ways of evaluating that are kept as a specification also compare as `convTmWith`
    says. -/
def GlueCmp.stores (c : GlueCmp) : Bool :=
  match c.lit, c.head with
  | .unrolled, _ | _, .terms => false
  | _, .shared => true

/-- Answer `q`, with a table, or as `convTyWith` and the others say. -/
def answer (fuel : Nat) (S : Sig) (q : Question) : CheckOutcome q.Answer :=
  match cmp.stores with
  | true => (q.stored fuel S Stored.start).1
  | false => q.direct fuel S

/-- Fuel-bounded judgmental type conversion `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A ≡ B`. -/
abbrev convTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : CheckOutcome Bool :=
  answer fuel S (.ty true Φ Γ A B)

/-- Fuel-bounded type-directed judgmental term conversion `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t ≡ u : A`. -/
abbrev convTm (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) :
    CheckOutcome Bool :=
  answer fuel S (.tm true Φ Γ t u A)

end Feijoa.Kernel
