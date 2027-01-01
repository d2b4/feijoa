import Feijoa.Extract.Residualize.BaseDefs

/-!
# From one form of a pair to another

A function on types can be translated for a type that is not known. An example is a search that takes a family `P` of types,
calls itself with another family, and gives a number `x` with an element of `P x`. The program for an unknown `P` holds the
number alone. Where `P x` is `leq m x`, the result should be a pair of the number and a unit value. `EShape.recast` says how
to get one form from the other: it takes the first part, or adds the unit value.

Only pairs and sums are converted, which takes a fixed number of steps for each type
(`EShape.recast_loopFree`, `Feijoa/Cost/Recast.lean`). A list would need a loop over its items, and a function would do
the work again at each call. Inside a loop of the program that is a large cost which nobody wrote, so the extractor
refuses such a program instead.
-/

namespace Feijoa.Extract

/-- An expression, with its type. -/
abbrev SomeExpr (Γ : List IRTy) := (T : IRTy) × IRExpr Γ T

/-- The value of a type of which programs keep nothing but unit values, such as `Unit * Unit`. -/
def EShape.unitValue (Γ : List IRTy) : EShape → Option (SomeExpr Γ)
  | .unit | .proof => some ⟨.unit, .unitLit⟩
  | .sigL s | .sigR s | .piDrop s => s.unitValue Γ
  | .sigB s1 s2 =>
      match s1.unitValue Γ, s2.unitValue Γ with
      | some ⟨T1, e1⟩, some ⟨T2, e2⟩ => some ⟨.pair T1 T2, .pair e1 e2⟩
      | _, _ => none
  | .piKeep s1 s2 =>
      match s1.toIR with
      | none => none
      | some T1 =>
          match s2.unitValue (T1 :: Γ) with
          | some ⟨T2, e2⟩ => some ⟨.arr T1 T2, .lam e2⟩
          | none => none
  | _ => none

/-- The shapes of the two parts of a pair, or of a function's argument and result. -/
def EShape.sigParts : EShape → Option (EShape × EShape)
  | .sigL s1 => some (s1, .erased)
  | .sigR s2 => some (.erased, s2)
  | .sigB s1 s2 => some (s1, s2)
  | _ => none

/-- The first part of a value of the shape, if a program keeps it. -/
def EShape.fstOf {Γ : List IRTy} : EShape → SomeExpr Γ → Option (SomeExpr Γ)
  | .sigL _, e => some e
  | .sigB _ _, ⟨.pair T1 _, e⟩ => some ⟨T1, .fst e⟩
  | _, _ => none

/-- The second part of a value of the shape, if a program keeps it. -/
def EShape.sndOf {Γ : List IRTy} : EShape → SomeExpr Γ → Option (SomeExpr Γ)
  | .sigR _, e => some e
  | .sigB _ _, ⟨.pair _ T2, e⟩ => some ⟨T2, .snd e⟩
  | _, _ => none

/-- A pair of the shape, from its parts. -/
def EShape.pairOf {Γ : List IRTy} : EShape → Option (SomeExpr Γ) → Option (SomeExpr Γ) → Option (SomeExpr Γ)
  | .sigL _, e1, _ => e1
  | .sigR _, _, e2 => e2
  | .sigB _ _, some ⟨T1, e1⟩, some ⟨T2, e2⟩ => some ⟨.pair T1 T2, .pair e1 e2⟩
  | _, _, _ => none

/-- The proof that two types are the same, if they are. -/
def IRTy.same : (A B : IRTy) → Option (PLift (A = B))
  | .unit, .unit | .bool, .bool | .nat, .nat => some ⟨rfl⟩
  | .list A, .list A' =>
      match A.same A' with
      | some ⟨h⟩ => some ⟨congrArg _ h⟩
      | none => none
  | .pair A B, .pair A' B' | .sum A B, .sum A' B' | .arr A B, .arr A' B' =>
      match A.same A', B.same B' with
      | some ⟨h⟩, some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
      | _, _ => none
  | _, _ => none

/-- The expression, if it has the type `T`. -/
def SomeExpr.at {Γ : List IRTy} (T : IRTy) : SomeExpr Γ → Option (IRExpr Γ T)
  | ⟨T', e⟩ =>
      match T'.same T with
      | some ⟨h⟩ => some (h ▸ e)
      | none => none

/-- A way to get values of one shape from those of another. The expression has the given value as its last variable. -/
abbrev Recast := EShape → EShape → (T : IRTy) → (Γ : List IRTy) → Option (SomeExpr (T :: Γ))

namespace Recast

/-- A part at the shape `s'`, from `e`, the same part at the shape `s`. -/
def part (r : Recast) (s s' : EShape) {Γ : List IRTy} (e : Option (SomeExpr Γ)) : Option (SomeExpr Γ) :=
  match s.toIR, e with
  | none, _ => s'.unitValue Γ
  | some _, none => none
  | some _, some ⟨T, e⟩ =>
      match r s s' T Γ with
      | none => none
      | some ⟨T', c⟩ => some ⟨T', .letIn e c⟩

/-- The type of an item of a list or a part of a sum: programs hold a unit value for what is left out. -/
def itemTy (s : EShape) : IRTy := s.toIR.getD .unit

/-- An item of a list or a part of a sum at the shape `s'`, from the same at the shape `s`. -/
def item (r : Recast) (s s' : EShape) (T : IRTy) (Γ : List IRTy) : Option (IRExpr (T :: Γ) (itemTy s')) :=
  match s'.toIR with
  | none => SomeExpr.at _ ⟨.unit, .unitLit⟩
  | some _ =>
      match s.toIR with
      | none =>
          match s'.unitValue (T :: Γ) with
          | none => none
          | some e => e.at _
      | some _ =>
          match r s s' T Γ with
          | none => none
          | some e => e.at _

def sum (r : Recast) (s1 s2 : EShape) : EShape → (T : IRTy) → (Γ : List IRTy) → Option (SomeExpr (T :: Γ))
  | .sum s1' s2', .sum T1 T2, Γ =>
      match r.item s1 s1' T1 (.sum T1 T2 :: Γ), r.item s2 s2' T2 (.sum T1 T2 :: Γ) with
      | some c1, some c2 => some ⟨.sum (itemTy s1') (itemTy s2'), .sumCase (.inl c1) (.inr c2) (.var .here)⟩
      | _, _ => none
  | _, _, _ => none

def sigma (r : Recast) (s s' : EShape) (T : IRTy) (Γ : List IRTy) : Option (SomeExpr (T :: Γ)) :=
  match s.sigParts, s'.sigParts with
  | some (s1, s2), some (s1', s2') =>
      s'.pairOf (r.part s1 s1' (s.fstOf ⟨T, .var .here⟩)) (r.part s2 s2' (s.sndOf ⟨T, .var .here⟩))
  | _, _ => none

end Recast

/-- The last variable, whose value has the shape `s`, at another shape of the same type. The first argument bounds the
    depth of the shapes. -/
def EShape.recast : Nat → Recast
  | 0, _, _, _, _ => none
  | fuel + 1, s, s', T, Γ =>
      if s.agrees false s' then some ⟨T, .var .here⟩
      else
        match s with
        | .sum s1 s2 => (EShape.recast fuel).sum s1 s2 s' T Γ
        | s => (EShape.recast fuel).sigma s s' T Γ

/-- The number of nodes of a shape. -/
def EShape.size : EShape → Nat
  | .erased | .unit | .proof | .bool | .nat | .fin => 1
  | .list s | .sigL s | .sigR s | .piDrop s => s.size + 1
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.size + s2.size + 1

end Feijoa.Extract
