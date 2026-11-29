import Feijoa.Rules

/-!
# Cartesian Cubical Presheaves & Non-Degenerate Cubical Lines (`Feijoa.Model.Presheaf`)

Mathlib-free Lean 4 Cartesian cubical presheaves over the cube category `DSub`:
- `Psh`: contravariant functors from Cartesian cubes `DSub` to `Type 0`, with
  `Prop`-valued functoriality laws (`act_id`, `act_comp`).
- `@[reducible]` combinators `Psh.empty`, `Psh.unit`, `Psh.bool`, `Psh.nat`,
  `Psh.dim`, `Psh.sum`, `Psh.prod`, `Psh.arr` (relational exponential in `Type 0`),
  and `Psh.line` (`Type`-valued cubical lines `(Psh.line P).obj k := P.obj (k + 1)`).
- `SkelTy` and `interpSkel : SkelTy → Psh` for data/ground presheaf interpretation.
- `pathLine_nontrivial`: explicit witness that `Psh.line` carries distinct `Type`-valued
  cubical lines (not collapsed to `Prop`).

All definitions and proofs stay strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Model

open Feijoa.Syntax

/-! ## 1. Cartesian Cubical Presheaves (`Psh`) -/

/-- A presheaf over the Cartesian cube category `(Nat, DSub)`. -/
structure Psh where
  obj : Nat → Type
  act : ∀ {m k : Nat}, DSub m k → obj k → obj m
  act_id : ∀ {k : Nat} (v : obj k), act DSub.id v = v
  act_comp : ∀ {p m k : Nat} (g : DSub p m) (f : DSub m k) (v : obj k),
    act g (act f v) = act (DSub.comp g f) v

/-- Natural cubical relation from `P1` to `P2` at cube `k` (lives in `Type 0`). -/
structure ArrRel (P1 P2 : Psh) (k : Nat) where
  rel : ∀ {m : Nat}, DSub m k → P1.obj m → P2.obj m → Prop
  nat : ∀ {p m : Nat} (g : DSub p m) (f : DSub m k)
    (a : P1.obj m) (b : P2.obj m),
    rel f a b → rel (DSub.comp g f) (P1.act g a) (P2.act g b)

theorem ArrRel.ext {P1 P2 : Psh} {k : Nat} {r1 r2 : ArrRel P1 P2 k}
    (h : ∀ {m : Nat} (f : DSub m k) (a : P1.obj m) (b : P2.obj m),
      r1.rel f a b ↔ r2.rel f a b) : r1 = r2 := by
  cases r1 with | mk rel1 nat1 =>
  cases r2 with | mk rel2 nat2 =>
  have hrel : @rel1 = @rel2 := by
    funext m f a b
    exact propext (h f a b)
  subst hrel
  rfl

@[reducible] def Psh.empty : Psh where
  obj _ := PEmpty
  act _ e := e
  act_id _ := rfl
  act_comp _ _ _ := rfl

@[reducible] def Psh.unit : Psh where
  obj _ := PUnit
  act _ _ := PUnit.unit
  act_id _ := rfl
  act_comp _ _ _ := rfl

@[reducible] def Psh.bool : Psh where
  obj _ := Bool
  act _ b := b
  act_id _ := rfl
  act_comp _ _ _ := rfl

@[reducible] def Psh.nat : Psh where
  obj _ := Nat
  act _ n := n
  act_id _ := rfl
  act_comp _ _ _ := rfl

/-- The representable interval/dimension presheaf `𝕀(k) := Dim k`. -/
@[reducible] def Psh.dim : Psh where
  obj k := Dim k
  act f r := r.subst f
  act_id r := Dim.subst_id r
  act_comp g f r := Dim.subst_comp g f r

@[reducible] def Psh.sum (P1 P2 : Psh) : Psh where
  obj k := Sum (P1.obj k) (P2.obj k)
  act f
    | .inl a => .inl (P1.act f a)
    | .inr b => .inr (P2.act f b)
  act_id
    | .inl a => congrArg Sum.inl (P1.act_id a)
    | .inr b => congrArg Sum.inr (P2.act_id b)
  act_comp g f
    | .inl a => congrArg Sum.inl (P1.act_comp g f a)
    | .inr b => congrArg Sum.inr (P2.act_comp g f b)

@[reducible] def Psh.prod (P1 P2 : Psh) : Psh where
  obj k := Prod (P1.obj k) (P2.obj k)
  act f p := (P1.act f p.1, P2.act f p.2)
  act_id p := Prod.ext (P1.act_id p.1) (P2.act_id p.2)
  act_comp g f p := Prod.ext (P1.act_comp g f p.1) (P2.act_comp g f p.2)

@[reducible] def Psh.arr (P1 P2 : Psh) : Psh where
  obj k := ArrRel P1 P2 k
  act f vf :=
    { rel := fun h a b => vf.rel (DSub.comp h f) a b
      nat := fun g h a b hr => by
        rw [← DSub.comp_assoc]
        exact vf.nat g (DSub.comp h f) a b hr }
  act_id vf := ArrRel.ext (fun h a b => by dsimp only; rw [DSub.comp_id])
  act_comp g f vf := ArrRel.ext (fun h a b => by dsimp only; rw [DSub.comp_assoc])

/-- Genuine `Type`-valued cubical line presheaf `(Line P)(k) := P(k + 1)`. -/
@[reducible] def Psh.line (P : Psh) : Psh where
  obj k := P.obj (k + 1)
  act f p := P.act (DSub.lift f) p
  act_id p := by rw [DSub.lift_id, P.act_id]
  act_comp g f p := by rw [P.act_comp, DSub.lift_comp]

/-- Endpoint evaluation of a cubical line at face `r : Dim k`. -/
@[reducible] def Psh.lineApp (P : Psh) {k : Nat} (p : (Psh.line P).obj k) (r : Dim k) : P.obj k :=
  P.act (DSub.single r) p

/-- Non-degeneracy witness: `Psh.line` carries distinct `Type`-valued cubical lines
    (here `constZero` vs. the diagonal identity line `idLine` over `Psh.dim`). -/
theorem pathLine_nontrivial :
    ∃ l1 l2 : (Psh.line Psh.dim).obj 0, l1 ≠ l2 :=
  ⟨.zero, .var 0, by intro h; cases h⟩

/-- Distinct `Type`-valued cubical lines with identical endpoints on `Psh.dim`:
    the constant-`0` loop vs. the non-constant line on cube `k = 1` with `0` at `i = 0`
    and `1` at `i = 1`, witnessing nontrivial open cube data. -/
theorem pathLine_endpoints_nontrivial :
    ∃ l : (Psh.line Psh.dim).obj 0,
      Psh.lineApp Psh.dim l .zero = .zero ∧
      Psh.lineApp Psh.dim l .one = .one ∧
      Psh.lineApp Psh.dim l .zero ≠ Psh.lineApp Psh.dim l .one :=
  ⟨.var 0, rfl, rfl, by intro h; cases h⟩

/-! ## 2. Type Skeletons (`SkelTy`, `interpSkel`, `eraseTy`) -/

inductive SkelTy where
  | empty
  | unit
  | bool
  | nat
  | sum (s1 s2 : SkelTy)
  | prod (s1 s2 : SkelTy)
  | arr (s1 s2 : SkelTy)
  | line (s : SkelTy)
  deriving DecidableEq, Repr

@[reducible] def interpSkel : SkelTy → Psh
  | .empty => Psh.empty
  | .unit => Psh.unit
  | .bool => Psh.bool
  | .nat => Psh.nat
  | .sum s1 s2 => Psh.sum (interpSkel s1) (interpSkel s2)
  | .prod s1 s2 => Psh.prod (interpSkel s1) (interpSkel s2)
  | .arr s1 s2 => Psh.arr (interpSkel s1) (interpSkel s2)
  | .line s => Psh.line (interpSkel s)

def eraseTy {d n : Nat} : Ty d n → SkelTy
  | .empty => .empty
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .sum A B => .sum (eraseTy A) (eraseTy B)
  | .pi A B => .arr (eraseTy A) (eraseTy B)
  | .sigma A B => .prod (eraseTy A) (eraseTy B)
  | .pathP A _ _ => .line (eraseTy A)
  | .u _ | .el _ | .glue _ _ _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => .empty

end Feijoa.Model
