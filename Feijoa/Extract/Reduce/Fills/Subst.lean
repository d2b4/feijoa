import Feijoa.Syntax.SubstLaws
import Feijoa.Extract.Reduce.Fills.Basic

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## `TyFills` and `TmFills` under substitution -/

theorem or_dead_dsubst {D D' : Prop} {k d : Nat} {φ : Cof d} (h : D → D') (σ : DSub k d) :
    D ∨ DeadFace φ → D' ∨ DeadFace (φ.dsubst σ) := Or.imp h (·.dsubst σ)

local macro "fills_dsubst" : tactic => `(tactic| (
  intros
  rename_i hD
  simp only [Ty.dsubst, Tm.dsubst, Cof.dsubst]
  first
  | exact .dropped (hD ‹_›)
  | (constructor <;> solve_by_elim [or_dead_dsubst])))

theorem TyFills.dsubst' {D : Prop} {d n : Nat} {A A' : Ty d n} (h : TyFills D A A') :
    ∀ {D' : Prop} {k : Nat} (σ : DSub k d), (D → D') → TyFills D' (A.dsubst σ) (A'.dsubst σ) := by
  induction h using TyFills.rec
    (motive_2 := fun D {d _} t t' _ => ∀ {D' : Prop} {k : Nat} (σ : DSub k d), (D → D') →
      TmFills D' (t.dsubst σ) (t'.dsubst σ)) <;> fills_dsubst

theorem TmFills.dsubst' {D : Prop} {d n : Nat} {t t' : Tm d n} (h : TmFills D t t') :
    ∀ {D' : Prop} {k : Nat} (σ : DSub k d), (D → D') → TmFills D' (t.dsubst σ) (t'.dsubst σ) := by
  induction h using TmFills.rec
    (motive_1 := fun D {d _} A A' _ => ∀ {D' : Prop} {k : Nat} (σ : DSub k d), (D → D') →
      TyFills D' (A.dsubst σ) (A'.dsubst σ)) <;> fills_dsubst

theorem TyFills.dsubst {D : Prop} {k d n : Nat} {A A' : Ty d n} (h : TyFills D A A')
    (σ : DSub k d) : TyFills D (A.dsubst σ) (A'.dsubst σ) := h.dsubst' σ fun h => h

theorem TmFills.dsubst {D : Prop} {k d n : Nat} {t t' : Tm d n} (h : TmFills D t t')
    (σ : DSub k d) : TmFills D (t.dsubst σ) (t'.dsubst σ) := h.dsubst' σ fun h => h

/-- Fewer places can be filled in if fewer faces cannot hold. -/
theorem TyFills.mono {D D' : Prop} {d n : Nat} {A A' : Ty d n} (h : TyFills D A A')
    (hD : D → D') : TyFills D' A A' := by
  have h0 := h.dsubst' DSub.id hD
  rwa [Ty.dsubst_id, Ty.dsubst_id] at h0

theorem TmFills.mono {D D' : Prop} {d n : Nat} {t t' : Tm d n} (h : TmFills D t t')
    (hD : D → D') : TmFills D' t t' := by
  have h0 := h.dsubst' DSub.id hD
  rwa [Tm.dsubst_id, Tm.dsubst_id] at h0

local macro "fills_tren" : tactic => `(tactic| (
  intros
  simp only [Ty.tren, Tm.tren]
  first
  | exact .dropped ‹_›
  | (constructor <;> solve_by_elim)))

theorem TyFills.tren {D : Prop} {d n : Nat} {A A' : Ty d n} (h : TyFills D A A') :
    ∀ {m : Nat} (ρ : TRen m n), TyFills D (A.tren ρ) (A'.tren ρ) := by
  induction h using TyFills.rec
    (motive_2 := fun D {_ n} t t' _ => ∀ {m : Nat} (ρ : TRen m n),
      TmFills D (t.tren ρ) (t'.tren ρ)) <;> fills_tren

theorem TmFills.tren {D : Prop} {d n : Nat} {t t' : Tm d n} (h : TmFills D t t') :
    ∀ {m : Nat} (ρ : TRen m n), TmFills D (t.tren ρ) (t'.tren ρ) := by
  induction h using TmFills.rec
    (motive_1 := fun D {_ n} A A' _ => ∀ {m : Nat} (ρ : TRen m n),
      TyFills D (A.tren ρ) (A'.tren ρ)) <;> fills_tren

/-- Two term substitutions whose terms are filled in pointwise. -/
abbrev SubFills (D : Prop) {d m n : Nat} (γ γ' : TSub d m n) : Prop := ∀ x, TmFills D (γ x) (γ' x)

theorem SubFills.refl {D : Prop} {d m n : Nat} (γ : TSub d m n) : SubFills D γ γ := fun _ => .refl _

theorem SubFills.mono {D D' : Prop} {d m n : Nat} {γ γ' : TSub d m n} (h : SubFills D γ γ')
    (hD : D → D') : SubFills D' γ γ' := fun x => (h x).mono hD

theorem SubFills.orInl {D E : Prop} {d m n : Nat} {γ γ' : TSub d m n} (h : SubFills D γ γ') :
    SubFills (D ∨ E) γ γ' := h.mono .inl

theorem SubFills.lift {D : Prop} {d m n : Nat} {γ γ' : TSub d m n} (h : SubFills D γ γ') :
    SubFills D (TSub.lift γ) (TSub.lift γ') :=
  Fin.cases (.refl _) fun x => (h x).tren _

theorem SubFills.lift2 {D : Prop} {d m n : Nat} {γ γ' : TSub d m n} (h : SubFills D γ γ') :
    SubFills D (TSub.lift2 γ) (TSub.lift2 γ') := h.lift.lift

theorem SubFills.lift3 {D : Prop} {d m n : Nat} {γ γ' : TSub d m n} (h : SubFills D γ γ') :
    SubFills D (TSub.lift3 γ) (TSub.lift3 γ') := h.lift.lift.lift

theorem SubFills.dshift {D : Prop} {d m n : Nat} {γ γ' : TSub d m n} (h : SubFills D γ γ') :
    SubFills D (TSub.dshift γ) (TSub.dshift γ') := fun x => (h x).dsubst _

local macro "fills_tsubst" : tactic => `(tactic| (
  intros
  rename_i hγ
  simp only [Ty.tsubst, Tm.tsubst]
  first
  | exact .dropped ‹_›
  | exact hγ _
  | (constructor <;>
      solve_by_elim [SubFills.lift, SubFills.lift2, SubFills.lift3, SubFills.dshift, SubFills.orInl])))

theorem TyFills.tsubst {D : Prop} {d n : Nat} {A A' : Ty d n} (h : TyFills D A A') :
    ∀ {m : Nat} {γ γ' : TSub d m n}, SubFills D γ γ' → TyFills D (A.tsubst γ) (A'.tsubst γ') := by
  induction h using TyFills.rec
    (motive_2 := fun D {d n} t t' _ => ∀ {m : Nat} {γ γ' : TSub d m n}, SubFills D γ γ' →
      TmFills D (t.tsubst γ) (t'.tsubst γ')) <;> fills_tsubst

theorem TmFills.tsubst {D : Prop} {d n : Nat} {t t' : Tm d n} (h : TmFills D t t') :
    ∀ {m : Nat} {γ γ' : TSub d m n}, SubFills D γ γ' → TmFills D (t.tsubst γ) (t'.tsubst γ') := by
  induction h using TmFills.rec
    (motive_1 := fun D {d n} A A' _ => ∀ {m : Nat} {γ γ' : TSub d m n}, SubFills D γ γ' →
      TyFills D (A.tsubst γ) (A'.tsubst γ')) <;> fills_tsubst

theorem SubFills.cases {D : Prop} {d m n : Nat} {u u' : Tm d m} {γ γ' : TSub d m n}
    (hu : TmFills D u u') (h : SubFills D γ γ') :
    SubFills D (Fin.cases u γ : TSub d m (n + 1)) (Fin.cases u' γ') := Fin.cases hu h

theorem SubFills.single {D : Prop} {d n : Nat} {u u' : Tm d n} (h : TmFills D u u') :
    SubFills D (TSub.single u) (TSub.single u') := .cases h (.refl _)

theorem SubFills.replace0 {D : Prop} {d n : Nat} {u u' : Tm d (n + 1)} (h : TmFills D u u') :
    SubFills D (TSub.replace0 u) (TSub.replace0 u') := .cases h (.refl _)

theorem SubFills.pair2 {D : Prop} {d n : Nat} {u1 u1' u0 u0' : Tm d n} (h1 : TmFills D u1 u1')
    (h0 : TmFills D u0 u0') : SubFills D (TSub.pair2 u1 u0) (TSub.pair2 u1' u0') :=
  .cases h0 (.cases h1 (.refl _))

theorem SubFills.pair3 {D : Prop} {d n : Nat} {u2 u2' u1 u1' u0 u0' : Tm d n}
    (h2 : TmFills D u2 u2') (h1 : TmFills D u1 u1') (h0 : TmFills D u0 u0') :
    SubFills D (TSub.pair3 u2 u1 u0) (TSub.pair3 u2' u1' u0') :=
  .cases h0 (.cases h1 (.cases h2 (.refl _)))

theorem TyFills.tsubst1 {D : Prop} {d n : Nat} {A A' : Ty d (n + 1)} {u u' : Tm d n}
    (h : TyFills D A A') (hu : TmFills D u u') : TyFills D (A.tsubst1 u) (A'.tsubst1 u') :=
  h.tsubst (.single hu)

theorem TmFills.tsubst1 {D : Prop} {d n : Nat} {t t' : Tm d (n + 1)} {u u' : Tm d n}
    (h : TmFills D t t') (hu : TmFills D u u') : TmFills D (t.tsubst1 u) (t'.tsubst1 u') :=
  h.tsubst (.single hu)

theorem TyFills.tsubst2 {D : Prop} {d n : Nat} {A A' : Ty d (n + 2)} {u1 u1' u0 u0' : Tm d n}
    (h : TyFills D A A') (h1 : TmFills D u1 u1') (h0 : TmFills D u0 u0') :
    TyFills D (A.tsubst2 u1 u0) (A'.tsubst2 u1' u0') := h.tsubst (.pair2 h1 h0)

theorem TmFills.tsubst2 {D : Prop} {d n : Nat} {t t' : Tm d (n + 2)} {u1 u1' u0 u0' : Tm d n}
    (h : TmFills D t t') (h1 : TmFills D u1 u1') (h0 : TmFills D u0 u0') :
    TmFills D (t.tsubst2 u1 u0) (t'.tsubst2 u1' u0') := h.tsubst (.pair2 h1 h0)

theorem TmFills.tsubst3 {D : Prop} {d n : Nat} {t t' : Tm d (n + 3)}
    {u2 u2' u1 u1' u0 u0' : Tm d n} (h : TmFills D t t') (h2 : TmFills D u2 u2')
    (h1 : TmFills D u1 u1') (h0 : TmFills D u0 u0') :
    TmFills D (t.tsubst3 u2 u1 u0) (t'.tsubst3 u2' u1' u0') := h.tsubst (.pair3 h2 h1 h0)

end Feijoa.Extract
