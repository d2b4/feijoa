import Feijoa.Syntax.FastSubst.Defs

/-!
# Counted `FastSubst` wrappers and a flat `Dim` comparison (`Feijoa.Syntax.FastSubst.Counted`, issue #124)

`MonadTick` versions of the one-line `FastSubst` shorthands, so that counted sources (the HIT and
cubical reducts and the extraction reducer, issue #124 row 2) can call the counted passes through
the same names production uses:
- `{Ty,Tm}.tshiftFastM`, `{Ty,Tm}.dshiftFastM`: `shiftDTM` at the cuts of `tshiftFast`/`dshiftFast`;
- `{Ty,Tm}.dsubstFastM`: `dsubstFastAtM` under no binder;
- `{Ty,Tm}.tsubstFastM`: `tsubstFastAtM` under no binder;
- `Cof.dshiftFastM`, `Cof.dsubst1FastM`: `Cof.dshiftAtM` and `Cof.dsubstFastAtM` at the cuts of
  `Cof.dshiftFast` and `Cof.dsubst1Fast`.

Each is the counted source of its production shorthand: run in `Id` it is that shorthand by
definition, and `Feijoa/Cost/Subst.lean` proves the counted run's value and count.

`Dim.beq` is a monomorphic `Bool` equality on dimensions. Unlike `decide (r = s)` through the
derived `DecidableEq` instance, it compares in constant time with no boxed `Decidable`, so the
cost audit accepts it as a flat helper (`Dim.beq_eq_decide` relates the two).
-/

namespace Feijoa.Syntax

/-- `Ty.tshiftFast`'s counted source: `shiftDTM` with term cut `0` and offset `1`. -/
@[specialize] def Ty.tshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) : m (Ty d (n + 1)) :=
  A.shiftDTM 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

/-- `Tm.tshiftFast`'s counted source. -/
@[specialize] def Tm.tshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d n) : m (Tm d (n + 1)) :=
  t.shiftDTM 0 0 (Nat.le_refl _) 0 1 (Nat.le_refl _)

/-- `Ty.dshiftFast`'s counted source: `shiftDTM` with dimension cut `0` and offset `1`. -/
@[specialize] def Ty.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) : m (Ty (d + 1) n) :=
  A.shiftDTM 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

/-- `Tm.dshiftFast`'s counted source. -/
@[specialize] def Tm.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (t : Tm d n) : m (Tm (d + 1) n) :=
  t.shiftDTM 0 1 (Nat.le_refl _) 0 0 (Nat.le_refl _)

/-- `Ty.dsubstFast`'s counted source: `dsubstFastAtM` under no binder. -/
@[specialize] def Ty.dsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {k d n : Nat}
    (s : FastDSub k d) (A : Ty d n) : m (Ty k n) :=
  A.dsubstFastAtM s 0 rfl

/-- `Tm.dsubstFast`'s counted source. -/
@[specialize] def Tm.dsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {k d n : Nat}
    (s : FastDSub k d) (t : Tm d n) : m (Tm k n) :=
  t.dsubstFastAtM s 0 rfl

/-- `Ty.tsubstFast`'s counted source: `tsubstFastAtM` under no binder. -/
@[specialize] def Ty.tsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {d k n : Nat}
    (s : FastTSub d k n) (A : Ty d n) : m (Ty d k) :=
  A.tsubstFastAtM s 0 0 rfl rfl

/-- `Tm.tsubstFast`'s counted source. -/
@[specialize] def Tm.tsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {d k n : Nat}
    (s : FastTSub d k n) (t : Tm d n) : m (Tm d k) :=
  t.tsubstFastAtM s 0 0 rfl rfl

/-- `Cof.dshiftFast`'s counted source: `Cof.dshiftAtM` with dimension cut `0` and offset `1`. -/
@[specialize] def Cof.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (a : Cof d) : m (Cof (d + 1)) :=
  a.dshiftAtM 0 1 (Nat.le_refl _)

/-- `Cof.dsubst1Fast`'s counted source: `Cof.dsubstFastAtM` with `.single r` under no binder. -/
@[specialize] def Cof.dsubst1FastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (a : Cof (d + 1)) (r : Dim d) : m (Cof d) :=
  a.dsubstFastAtM (.single r) 0 rfl

theorem Ty.tshiftFastM_id {d n : Nat} (A : Ty d n) : Id.run A.tshiftFastM = A.tshiftFast := rfl
theorem Tm.tshiftFastM_id {d n : Nat} (t : Tm d n) : Id.run t.tshiftFastM = t.tshiftFast := rfl
theorem Ty.dshiftFastM_id {d n : Nat} (A : Ty d n) : Id.run A.dshiftFastM = A.dshiftFast := rfl
theorem Tm.dshiftFastM_id {d n : Nat} (t : Tm d n) : Id.run t.dshiftFastM = t.dshiftFast := rfl
theorem Ty.dsubstFastM_id {k d n : Nat} (s : FastDSub k d) (A : Ty d n) :
    Id.run (A.dsubstFastM s) = A.dsubstFast s := rfl
theorem Tm.dsubstFastM_id {k d n : Nat} (s : FastDSub k d) (t : Tm d n) :
    Id.run (t.dsubstFastM s) = t.dsubstFast s := rfl
theorem Ty.tsubstFastM_id {d k n : Nat} (s : FastTSub d k n) (A : Ty d n) :
    Id.run (A.tsubstFastM s) = A.tsubstFast s := rfl
theorem Tm.tsubstFastM_id {d k n : Nat} (s : FastTSub d k n) (t : Tm d n) :
    Id.run (t.tsubstFastM s) = t.tsubstFast s := rfl

theorem Cof.dshiftFastM_id {d : Nat} (a : Cof d) : Id.run a.dshiftFastM = a.dshiftFast := rfl
theorem Cof.dsubst1FastM_id {d : Nat} (a : Cof (d + 1)) (r : Dim d) :
    Id.run (a.dsubst1FastM r) = a.dsubst1Fast r := rfl

/-- Constant-time `Bool` equality on dimensions: endpoints by constructor, variables by index. -/
def Dim.beq {d : Nat} : Dim d → Dim d → Bool
  | .zero, .zero => true
  | .one, .one => true
  | .var i, .var j => if i.val = j.val then true else false
  | _, _ => false

theorem Dim.beq_eq_decide {d : Nat} (r s : Dim d) : Dim.beq r s = decide (r = s) := by
  cases r <;> cases s <;> simp only [Dim.beq, reduceCtorEq, decide_false, decide_true,
    Dim.var.injEq, Fin.ext_iff]
  split <;> simp_all

end Feijoa.Syntax
