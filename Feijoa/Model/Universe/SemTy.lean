import Feijoa.Model.Universe.Per

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 5. Stratified Canonical-Type Universe (`SemTyStep`, `SemTyAt`, `UnivPer`) -/

/-- Type-level semantic relation predicate for all universe levels strictly below `l`. -/
abbrev BelowPred (l : Nat) : Type :=
  ∀ {j : Nat}, j < l → ∀ {d : Nat}, Ty d 0 → Ty d 0 → CubPer d → Prop

/-- Semantic PER for codes in `U j` (`j < l`), parameterized by `Below`.
    Two codes `a1, a2 : Tm k 0` are equal in `U j` iff `El a1` and `El a2` denote
    the same semantic type at level `j`. -/
def UnivPerBelow {l : Nat} (Below : BelowPred l) (j : Nat) (hj : j < l) {d : Nat} : CubPer d where
  rel {_} _ a1 a2 := ∃ R : CubPer _, Below hj (.el a1) (.el a2) R

theorem univPerBelow_res {l : Nat} (Below : BelowPred l) (j : Nat) (hj : j < l)
    {k d : Nat} (σ : DSub k d) :
    (UnivPerBelow Below j hj).res σ = UnivPerBelow Below j hj := by
  ext m τ a1 a2; rfl

mutual
  /-- Unified open-dimension canonical-type semantic equality at level `l`, one step above `Below`.
      Every compound constructor carries top-level witness types at dimension `d` so that
      head reductions at all cube restrictions `ψ` are coherently equal to the restricted
      witnesses (preventing head drift even across empty-PER types like `Empty` vs `Unit → Empty`). -/
  inductive SemTyStep (S : Sig) {l : Nat} (Below : BelowPred l) :
      {d : Nat} → Ty d 0 → Ty d 0 → CubPer d → Prop where
    | empty {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .empty ∧ TySteps S (T2.dsubst ψ) .empty) →
        SemTyStep S Below T1 T2 EmptyPer
    | unit {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .unit ∧ TySteps S (T2.dsubst ψ) .unit) →
        SemTyStep S Below T1 T2 (UnitPer S)
    | bool {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .bool ∧ TySteps S (T2.dsubst ψ) .bool) →
        SemTyStep S Below T1 T2 (BoolPer S)
    | nat {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .nat ∧ TySteps S (T2.dsubst ψ) .nat) →
        SemTyStep S Below T1 T2 (NatPer S)
    | u {d : Nat} {T1 T2 : Ty d 0} (j : Nat) (hj : j < l) :
        (∀ {k : Nat} (ψ : DSub k d),
          (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T1.dsubst ψ) (.u j1)) ∧
          (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T2.dsubst ψ) (.u j2))) →
        SemTyStep S Below T1 T2 (UnivPerBelow Below j hj)
    | sum {d : Nat} {T1 T2 A10 B10 A20 B20 : Ty d 0} {RA RB : CubPer d} :
        TySteps S T1 (.sum A10 B10) →
        TySteps S T2 (.sum A20 B20) →
        SemTyStep S Below A10 A20 RA →
        SemTyStep S Below B10 B20 RB →
        (∀ {k : Nat} (ψ : DSub k d),
          SumBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (B10.dsubst ψ) (A20.dsubst ψ) (B20.dsubst ψ) (RA.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (SumPer S RA RB)
    | pi {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d} :
        TySteps S T1 (.pi A10 B10) →
        TySteps S T2 (.pi A20 B20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
          SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
        (∀ {k : Nat} (ψ : DSub k d),
          PiBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ) (RA.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (PiPer RA RB)
    | sigma {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d} :
        TySteps S T1 (.sigma A10 B10) →
        TySteps S T2 (.sigma A20 B20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
          SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
        (∀ {k : Nat} (ψ : DSub k d),
          SigmaBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ) (RA.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (SigmaPer RA RB)
    | pathP {d : Nat} {T1 T2 : Ty d 0} {A10 A20 : Ty (d + 1) 0} {a0 a1 a00 a10 b00 b10 : Tm d 0}
        {RA : CubPer (d + 1)} :
        TySteps S T1 (.pathP A10 a00 a10) →
        TySteps S T2 (.pathP A20 b00 b10) →
        SemTyStep S Below A10 A20 RA →
        RA.rel (DSub.single .zero) a00 a0 →
        RA.rel (DSub.single .zero) b00 a0 →
        RA.rel (DSub.single .one) a10 a1 →
        RA.rel (DSub.single .one) b10 a1 →
        (∀ {k : Nat} (ψ : DSub k d),
          PathPBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst (DSub.lift ψ)) (A20.dsubst (DSub.lift ψ))
            (a0.dsubst ψ) (a1.dsubst ψ) (RA.res (DSub.lift ψ))) →
        SemTyStep S Below T1 T2 (PathPPer RA a0 a1)
    | glue {d : Nat} {T1 T2 G10 G20 B10 B20 : Ty d 0} {φ φ10 φ20 : Cof d} {e e10 e20 : Tm d 0}
        {RT RB : CubPer d} :
        cofEvalId φ = false →
        cofEvalId φ10 = false →
        cofEvalId φ20 = false →
        TySteps S T1 (.glue φ10 G10 e10 B10) →
        TySteps S T2 (.glue φ20 G20 e20 B20) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ10 ↔ CofSat ψ φ) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ20 ↔ CofSat ψ φ) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
        SemTyStep S Below B10 B20 RB →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e10.dsubst ψ) (e.dsubst ψ) ∧
          (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e20.dsubst ψ) (e.dsubst ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
          SemTyStep S Below (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
        (∀ {k : Nat} (ψ : DSub k d), ¬ CofSat ψ φ →
          GlueBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (φ.dsubst ψ) (G10.dsubst ψ) (G20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ)
            (e.dsubst ψ) (RT.res ψ) (RB.res ψ)) →
        SemTyStep S Below T1 T2 (GluePer φ e RT RB)
    | list {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d} :
        TySteps S T1 (.list A10) →
        TySteps S T2 (.list A20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d),
          ListBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (ListPer S RA)
    | s1 {d : Nat} {T1 T2 : Ty d 0} :
        (∀ {k : Nat} (ψ : DSub k d),
          TySteps S (T1.dsubst ψ) .s1 ∧ TySteps S (T2.dsubst ψ) .s1) →
        SemTyStep S Below T1 T2 (S1Per S)
    | susp {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d} :
        TySteps S T1 (.susp A10) →
        TySteps S T2 (.susp A20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d),
          SuspBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (SuspPer S RA)
    | trunc {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d} :
        TySteps S T1 (.trunc A10) →
        TySteps S T2 (.trunc A20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d),
          TruncBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (TruncPer S RA)
    | id {d : Nat} {T1 T2 A10 A20 : Ty d 0} {a0 a1 a00 a10 b00 b10 : Tm d 0} {RA : CubPer d} :
        TySteps S T1 (.id A10 a00 a10) →
        TySteps S T2 (.id A20 b00 b10) →
        SemTyStep S Below A10 A20 RA →
        RA.rel DSub.id a00 a0 →
        RA.rel DSub.id b00 a0 →
        RA.rel DSub.id a10 a1 →
        RA.rel DSub.id b10 a1 →
        (∀ {k : Nat} (ψ : DSub k d),
          IdBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ)
            (a0.dsubst ψ) (a1.dsubst ψ) (RA.res ψ)) →
        SemTyStep S Below T1 T2 (IdPer S RA a0 a1)
    | quot {d : Nat} {T1 T2 A10 A20 : Ty d 0} {R10 R20 : Ty d 2} {RA : CubPer d} {RR : RelPer d} :
        TySteps S T1 (.quot A10 R10) →
        TySteps S T2 (.quot A20 R20) →
        SemTyStep S Below A10 A20 RA →
        (∀ {k : Nat} (ψ : DSub k d) {a01 a02 a11 a12 : Tm k 0},
          RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
          SemTyStep S Below ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11)) →
        (∀ {k : Nat} (ψ : DSub k d),
          QuotBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (R10.dsubst ψ) (R20.dsubst ψ) (RA.res ψ) (RR.res ψ)) →
        SemTyStep S Below T1 T2 (QuotPer S RA RR)
    | pushout {d : Nat} {T1 T2 A10 A20 B10 B20 C10 C20 : Ty d 0}
        {f g f10 g10 f20 g20 : Tm d 0} {RA RB RC : CubPer d} :
        TySteps S T1 (.pushout A10 B10 C10 f10 g10) →
        TySteps S T2 (.pushout A20 B20 C20 f20 g20) →
        SemTyStep S Below A10 A20 RA →
        SemTyStep S Below B10 B20 RB →
        SemTyStep S Below C10 C20 RC →
        (ArrowPer RC RA).rel DSub.id f10 f →
        (ArrowPer RC RA).rel DSub.id f20 f →
        (ArrowPer RC RB).rel DSub.id g10 g →
        (ArrowPer RC RB).rel DSub.id g20 g →
        (∀ {k : Nat} (ψ : DSub k d),
          PushoutBranch S Below (T1.dsubst ψ) (T2.dsubst ψ)
            (A10.dsubst ψ) (A20.dsubst ψ) (B10.dsubst ψ) (B20.dsubst ψ)
            (C10.dsubst ψ) (C20.dsubst ψ) (f.dsubst ψ) (g.dsubst ψ)
            (RA.res ψ) (RB.res ψ) (RC.res ψ)) →
        SemTyStep S Below T1 T2 (PushoutPer S RA RB RC f g)

  inductive SumBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 B10 A20 B20 A1 B1 A2 B2 : Ty k 0} {RA RB : CubPer k} :
        TySteps S T1 (.sum A1 B1) → TySteps S T2 (.sum A2 B2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below B1 B10 RB →
        SemTyStep S Below A2 A20 RA → SemTyStep S Below B2 B20 RB →
        SumBranch S Below T1 T2 A10 B10 A20 B20 RA RB

  inductive PiBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 1 → Ty k 1 → CubPer k → FamPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {B10 B20 B1 B2 : Ty k 1} {RA : CubPer k} {RB : FamPer k} :
        TySteps S T1 (.pi A1 B1) → TySteps S T2 (.pi A2 B2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)) →
        PiBranch S Below T1 T2 A10 A20 B10 B20 RA RB

  inductive SigmaBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 1 → Ty k 1 → CubPer k → FamPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {B10 B20 B1 B2 : Ty k 1} {RA : CubPer k} {RB : FamPer k} :
        TySteps S T1 (.sigma A1 B1) → TySteps S T2 (.sigma A2 B2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA.rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)) →
        SigmaBranch S Below T1 T2 A10 A20 B10 B20 RA RB

  inductive PathPBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty (k + 1) 0 → Ty (k + 1) 0 → Tm k 0 → Tm k 0 → CubPer (k + 1) → Prop where
    | mk {k : Nat} {T1 T2 : Ty k 0} {A10 A20 A1 A2 : Ty (k + 1) 0} {a0 a1 a0' a1' b0' b1' : Tm k 0}
        {RA : CubPer (k + 1)} :
        TySteps S T1 (.pathP A1 a0' a1') → TySteps S T2 (.pathP A2 b0' b1') →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        RA.rel (DSub.single .zero) a0' a0 → RA.rel (DSub.single .zero) b0' a0 →
        RA.rel (DSub.single .one) a1' a1 → RA.rel (DSub.single .one) b1' a1 →
        PathPBranch S Below T1 T2 A10 A20 a0 a1 RA

  inductive GlueBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Cof k → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Tm k 0 →
      CubPer k → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 G10 G20 B10 B20 G1 G2 B1 B2 : Ty k 0} {φ φ1 φ2 : Cof k}
        {e e1 e2 : Tm k 0} {RT RB : CubPer k} :
        cofEvalId φ1 = false → cofEvalId φ2 = false →
        TySteps S T1 (.glue φ1 G1 e1 B1) → TySteps S T2 (.glue φ2 G2 e2 B2) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ φ) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat τ φ) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
          SemTyStep S Below (G1.dsubst τ) (G10.dsubst τ) (RT.res τ)) →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
          SemTyStep S Below (G2.dsubst τ) (G20.dsubst τ) (RT.res τ)) →
        SemTyStep S Below B1 B10 RB → SemTyStep S Below B2 B20 RB →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ →
          (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e1.dsubst τ) (e.dsubst τ) ∧
          (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e2.dsubst τ) (e.dsubst τ)) →
        GlueBranch S Below T1 T2 φ G10 G20 B10 B20 e RT RB

  inductive ListBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {RA : CubPer k} :
        TySteps S T1 (.list A1) → TySteps S T2 (.list A2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        ListBranch S Below T1 T2 A10 A20 RA

  inductive SuspBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {RA : CubPer k} :
        TySteps S T1 (.susp A1) → TySteps S T2 (.susp A2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        SuspBranch S Below T1 T2 A10 A20 RA

  inductive TruncBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {RA : CubPer k} :
        TySteps S T1 (.trunc A1) → TySteps S T2 (.trunc A2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        TruncBranch S Below T1 T2 A10 A20 RA

  inductive IdBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Tm k 0 → Tm k 0 → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {a0 a1 a0' a1' b0' b1' : Tm k 0}
        {RA : CubPer k} :
        TySteps S T1 (.id A1 a0' a1') → TySteps S T2 (.id A2 b0' b1') →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        RA.rel DSub.id a0' a0 → RA.rel DSub.id b0' a0 →
        RA.rel DSub.id a1' a1 → RA.rel DSub.id b1' a1 →
        IdBranch S Below T1 T2 A10 A20 a0 a1 RA

  inductive QuotBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 2 → Ty k 2 → CubPer k → RelPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 : Ty k 0} {R10 R20 R1 R2 : Ty k 2}
        {RA : CubPer k} {RR : RelPer k} :
        TySteps S T1 (.quot A1 R1) → TySteps S T2 (.quot A2 R2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        (∀ {m : Nat} (τ : DSub m k) {a0 a1 : Tm m 0}, RA.rel τ a0 a0 → RA.rel τ a1 a1 →
          SemTyStep S Below ((R1.dsubst τ).tsubst2 a0 a1) ((R10.dsubst τ).tsubst2 a0 a1) (RR.at τ a0 a1)) →
        (∀ {m : Nat} (τ : DSub m k) {a0 a1 : Tm m 0}, RA.rel τ a0 a0 → RA.rel τ a1 a1 →
          SemTyStep S Below ((R2.dsubst τ).tsubst2 a0 a1) ((R20.dsubst τ).tsubst2 a0 a1) (RR.at τ a0 a1)) →
        QuotBranch S Below T1 T2 A10 A20 R10 R20 RA RR

  inductive PushoutBranch (S : Sig) {l : Nat} (Below : BelowPred l) :
      {k : Nat} → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 → Ty k 0 →
      Ty k 0 → Ty k 0 → Tm k 0 → Tm k 0 → CubPer k → CubPer k → CubPer k → Prop where
    | mk {k : Nat} {T1 T2 A10 A20 A1 A2 B10 B20 B1 B2 C10 C20 C1 C2 : Ty k 0}
        {f g f1 g1 f2 g2 : Tm k 0} {RA RB RC : CubPer k} :
        TySteps S T1 (.pushout A1 B1 C1 f1 g1) → TySteps S T2 (.pushout A2 B2 C2 f2 g2) →
        SemTyStep S Below A1 A10 RA → SemTyStep S Below A2 A20 RA →
        SemTyStep S Below B1 B10 RB → SemTyStep S Below B2 B20 RB →
        SemTyStep S Below C1 C10 RC → SemTyStep S Below C2 C20 RC →
        (ArrowPer RC RA).rel DSub.id f1 f → (ArrowPer RC RA).rel DSub.id f2 f →
        (ArrowPer RC RB).rel DSub.id g1 g → (ArrowPer RC RB).rel DSub.id g2 g →
        PushoutBranch S Below T1 T2 A10 A20 B10 B20 C10 C20 f g RA RB RC
end

/-- Unpacked structural induction principle on `SemTyStep`, hiding the auxiliary `*Branch` types. -/
theorem SemTyStep.ind {S : Sig} {l : Nat} {Below : BelowPred l}
    (P : ∀ {d : Nat}, Ty d 0 → Ty d 0 → CubPer d → Prop)
    (hempty : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .empty ∧ TySteps S (T2.dsubst ψ) .empty) →
      P T1 T2 EmptyPer)
    (hunit : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .unit ∧ TySteps S (T2.dsubst ψ) .unit) →
      P T1 T2 (UnitPer S))
    (hbool : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .bool ∧ TySteps S (T2.dsubst ψ) .bool) →
      P T1 T2 (BoolPer S))
    (hnat : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .nat ∧ TySteps S (T2.dsubst ψ) .nat) →
      P T1 T2 (NatPer S))
    (hu : ∀ {d : Nat} {T1 T2 : Ty d 0} (j : Nat) (hj : j < l),
      (∀ {k : Nat} (ψ : DSub k d),
        (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T1.dsubst ψ) (.u j1)) ∧
        (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T2.dsubst ψ) (.u j2))) →
      P T1 T2 (UnivPerBelow Below j hj))
    (hsum : ∀ {d : Nat} {T1 T2 A10 B10 A20 B20 : Ty d 0} {RA RB : CubPer d},
      TySteps S T1 (.sum A10 B10) → TySteps S T2 (.sum A20 B20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      SemTyStep S Below B10 B20 RB → P B10 B20 RB →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 B1 A2 B2,
        TySteps S (T1.dsubst ψ) (.sum A1 B1) ∧ TySteps S (T2.dsubst ψ) (.sum A2 B2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below B1 (B10.dsubst ψ) (RB.res ψ) ∧ P B1 (B10.dsubst ψ) (RB.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below B2 (B20.dsubst ψ) (RB.res ψ) ∧ P B2 (B20.dsubst ψ) (RB.res ψ)) →
      P T1 T2 (SumPer S RA RB))
    (hpi : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d},
      TySteps S T1 (.pi A10 B10) → TySteps S T2 (.pi A20 B20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1) ∧
        P ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 B1 B2,
        TySteps S (T1.dsubst ψ) (.pi A1 B1) ∧ TySteps S (T2.dsubst ψ) (.pi A2 B2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) →
      P T1 T2 (PiPer RA RB))
    (hsigma : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {B10 B20 : Ty d 1} {RA : CubPer d} {RB : FamPer d},
      TySteps S T1 (.sigma A10 B10) → TySteps S T2 (.sigma A20 B20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d) {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 →
        SemTyStep S Below ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1) ∧
        P ((B10.dsubst ψ).tsubst1 a1) ((B20.dsubst ψ).tsubst1 a2) (RB.at ψ a1)) →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 B1 B2,
        TySteps S (T1.dsubst ψ) (.sigma A1 B1) ∧ TySteps S (T2.dsubst ψ) (.sigma A2 B2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B1.dsubst τ).tsubst1 a) (((B10.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a)) ∧
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, (RA.res ψ).rel τ a a →
          SemTyStep S Below ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a) ∧
          P ((B2.dsubst τ).tsubst1 a) (((B20.dsubst ψ).dsubst τ).tsubst1 a) ((RB.res ψ).at τ a))) →
      P T1 T2 (SigmaPer RA RB))
    (hpathP : ∀ {d : Nat} {T1 T2 : Ty d 0} {A10 A20 : Ty (d + 1) 0} {a0 a1 a00 a10 b00 b10 : Tm d 0}
        {RA : CubPer (d + 1)},
      TySteps S T1 (.pathP A10 a00 a10) → TySteps S T2 (.pathP A20 b00 b10) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      RA.rel (DSub.single .zero) a00 a0 → RA.rel (DSub.single .zero) b00 a0 →
      RA.rel (DSub.single .one) a10 a1 → RA.rel (DSub.single .one) b10 a1 →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 a0' a1' b0' b1',
        TySteps S (T1.dsubst ψ) (.pathP A1 a0' a1') ∧
        TySteps S (T2.dsubst ψ) (.pathP A2 b0' b1') ∧
        SemTyStep S Below A1 (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        P A1 (A10.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        SemTyStep S Below A2 (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        P A2 (A20.dsubst (DSub.lift ψ)) (RA.res (DSub.lift ψ)) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .zero) a0' (a0.dsubst ψ) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .zero) b0' (a0.dsubst ψ) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .one) a1' (a1.dsubst ψ) ∧
        (RA.res (DSub.lift ψ)).rel (DSub.single .one) b1' (a1.dsubst ψ)) →
      P T1 T2 (PathPPer RA a0 a1))
    (hglue : ∀ {d : Nat} {T1 T2 G10 G20 B10 B20 : Ty d 0} {φ φ10 φ20 : Cof d} {e e10 e20 : Tm d 0}
        {RT RB : CubPer d},
      cofEvalId φ = false → cofEvalId φ10 = false → cofEvalId φ20 = false →
      TySteps S T1 (.glue φ10 G10 e10 B10) → TySteps S T2 (.glue φ20 G20 e20 B20) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ10 ↔ CofSat ψ φ) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ20 ↔ CofSat ψ φ) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ) ∧
        P (G10.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
      SemTyStep S Below B10 B20 RB → P B10 B20 RB →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e10.dsubst ψ) (e.dsubst ψ) ∧
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e20.dsubst ψ) (e.dsubst ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ) ∧
        P (T1.dsubst ψ) (T2.dsubst ψ) (RT.res ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ) ∧
        P (T1.dsubst ψ) (G10.dsubst ψ) (RT.res ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
        SemTyStep S Below (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ) ∧
        P (T2.dsubst ψ) (G20.dsubst ψ) (RT.res ψ)) →
      (∀ {k : Nat} (ψ : DSub k d), ¬ CofSat ψ φ →
        ∃ φ1 G1 e1 B1 φ2 G2 e2 B2,
          cofEvalId φ1 = false ∧ cofEvalId φ2 = false ∧
          TySteps S (T1.dsubst ψ) (.glue φ1 G1 e1 B1) ∧
          TySteps S (T2.dsubst ψ) (.glue φ2 G2 e2 B2) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ1 ↔ CofSat τ (φ.dsubst ψ)) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ2 ↔ CofSat τ (φ.dsubst ψ)) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
            SemTyStep S Below (G1.dsubst τ) ((G10.dsubst ψ).dsubst τ) ((RT.res ψ).res τ) ∧
            P (G1.dsubst τ) ((G10.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
            SemTyStep S Below (G2.dsubst τ) ((G20.dsubst ψ).dsubst τ) ((RT.res ψ).res τ) ∧
            P (G2.dsubst τ) ((G20.dsubst ψ).dsubst τ) ((RT.res ψ).res τ)) ∧
          SemTyStep S Below B1 (B10.dsubst ψ) (RB.res ψ) ∧ P B1 (B10.dsubst ψ) (RB.res ψ) ∧
          SemTyStep S Below B2 (B20.dsubst ψ) (RB.res ψ) ∧ P B2 (B20.dsubst ψ) (RB.res ψ) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ (φ.dsubst ψ) →
            (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id
              (e1.dsubst τ) ((e.dsubst ψ).dsubst τ) ∧
            (EquivPer ((RT.res ψ).res τ) ((RB.res ψ).res τ)).rel DSub.id
              (e2.dsubst τ) ((e.dsubst ψ).dsubst τ))) →
      P T1 T2 (GluePer φ e RT RB))
    (hlist : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d},
      TySteps S T1 (.list A10) → TySteps S T2 (.list A20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2,
        TySteps S (T1.dsubst ψ) (.list A1) ∧ TySteps S (T2.dsubst ψ) (.list A2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ)) →
      P T1 T2 (ListPer S RA))
    (hs1 : ∀ {d : Nat} {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d),
        TySteps S (T1.dsubst ψ) .s1 ∧ TySteps S (T2.dsubst ψ) .s1) →
      P T1 T2 (S1Per S))
    (hsusp : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d},
      TySteps S T1 (.susp A10) → TySteps S T2 (.susp A20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2,
        TySteps S (T1.dsubst ψ) (.susp A1) ∧ TySteps S (T2.dsubst ψ) (.susp A2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ)) →
      P T1 T2 (SuspPer S RA))
    (htrunc : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {RA : CubPer d},
      TySteps S T1 (.trunc A10) → TySteps S T2 (.trunc A20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2,
        TySteps S (T1.dsubst ψ) (.trunc A1) ∧ TySteps S (T2.dsubst ψ) (.trunc A2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ)) →
      P T1 T2 (TruncPer S RA))
    (hid : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {a0 a1 a00 a10 b00 b10 : Tm d 0} {RA : CubPer d},
      TySteps S T1 (.id A10 a00 a10) → TySteps S T2 (.id A20 b00 b10) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      RA.rel DSub.id a00 a0 → RA.rel DSub.id b00 a0 →
      RA.rel DSub.id a10 a1 → RA.rel DSub.id b10 a1 →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 a0' a1' b0' b1',
        TySteps S (T1.dsubst ψ) (.id A1 a0' a1') ∧
        TySteps S (T2.dsubst ψ) (.id A2 b0' b1') ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧
        P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧
        P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        (RA.res ψ).rel DSub.id a0' (a0.dsubst ψ) ∧
        (RA.res ψ).rel DSub.id b0' (a0.dsubst ψ) ∧
        (RA.res ψ).rel DSub.id a1' (a1.dsubst ψ) ∧
        (RA.res ψ).rel DSub.id b1' (a1.dsubst ψ)) →
      P T1 T2 (IdPer S RA a0 a1))
    (hquot : ∀ {d : Nat} {T1 T2 A10 A20 : Ty d 0} {R10 R20 : Ty d 2} {RA : CubPer d} {RR : RelPer d},
      TySteps S T1 (.quot A10 R10) → TySteps S T2 (.quot A20 R20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      (∀ {k : Nat} (ψ : DSub k d) {a01 a02 a11 a12 : Tm k 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 →
        SemTyStep S Below ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11) ∧
        P ((R10.dsubst ψ).tsubst2 a01 a11) ((R20.dsubst ψ).tsubst2 a02 a12) (RR.at ψ a01 a11)) →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 R1 R2,
        TySteps S (T1.dsubst ψ) (.quot A1 R1) ∧ TySteps S (T2.dsubst ψ) (.quot A2 R2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        (∀ {m : Nat} (τ : DSub m k) {a0 a1 : Tm m 0}, (RA.res ψ).rel τ a0 a0 → (RA.res ψ).rel τ a1 a1 →
          SemTyStep S Below ((R1.dsubst τ).tsubst2 a0 a1) (((R10.dsubst ψ).dsubst τ).tsubst2 a0 a1) ((RR.res ψ).at τ a0 a1) ∧
          P ((R1.dsubst τ).tsubst2 a0 a1) (((R10.dsubst ψ).dsubst τ).tsubst2 a0 a1) ((RR.res ψ).at τ a0 a1)) ∧
        (∀ {m : Nat} (τ : DSub m k) {a0 a1 : Tm m 0}, (RA.res ψ).rel τ a0 a0 → (RA.res ψ).rel τ a1 a1 →
          SemTyStep S Below ((R2.dsubst τ).tsubst2 a0 a1) (((R20.dsubst ψ).dsubst τ).tsubst2 a0 a1) ((RR.res ψ).at τ a0 a1) ∧
          P ((R2.dsubst τ).tsubst2 a0 a1) (((R20.dsubst ψ).dsubst τ).tsubst2 a0 a1) ((RR.res ψ).at τ a0 a1))) →
      P T1 T2 (QuotPer S RA RR))
    (hpushout : ∀ {d : Nat} {T1 T2 A10 A20 B10 B20 C10 C20 : Ty d 0}
      {f g f10 g10 f20 g20 : Tm d 0} {RA RB RC : CubPer d},
      TySteps S T1 (.pushout A10 B10 C10 f10 g10) →
      TySteps S T2 (.pushout A20 B20 C20 f20 g20) →
      SemTyStep S Below A10 A20 RA → P A10 A20 RA →
      SemTyStep S Below B10 B20 RB → P B10 B20 RB →
      SemTyStep S Below C10 C20 RC → P C10 C20 RC →
      (ArrowPer RC RA).rel DSub.id f10 f → (ArrowPer RC RA).rel DSub.id f20 f →
      (ArrowPer RC RB).rel DSub.id g10 g → (ArrowPer RC RB).rel DSub.id g20 g →
      (∀ {k : Nat} (ψ : DSub k d), ∃ A1 A2 B1 B2 C1 C2 f1 g1 f2 g2,
        TySteps S (T1.dsubst ψ) (.pushout A1 B1 C1 f1 g1) ∧
        TySteps S (T2.dsubst ψ) (.pushout A2 B2 C2 f2 g2) ∧
        SemTyStep S Below A1 (A10.dsubst ψ) (RA.res ψ) ∧ P A1 (A10.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below A2 (A20.dsubst ψ) (RA.res ψ) ∧ P A2 (A20.dsubst ψ) (RA.res ψ) ∧
        SemTyStep S Below B1 (B10.dsubst ψ) (RB.res ψ) ∧ P B1 (B10.dsubst ψ) (RB.res ψ) ∧
        SemTyStep S Below B2 (B20.dsubst ψ) (RB.res ψ) ∧ P B2 (B20.dsubst ψ) (RB.res ψ) ∧
        SemTyStep S Below C1 (C10.dsubst ψ) (RC.res ψ) ∧ P C1 (C10.dsubst ψ) (RC.res ψ) ∧
        SemTyStep S Below C2 (C20.dsubst ψ) (RC.res ψ) ∧ P C2 (C20.dsubst ψ) (RC.res ψ) ∧
        (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id f1 (f.dsubst ψ) ∧
        (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id f2 (f.dsubst ψ) ∧
        (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id g1 (g.dsubst ψ) ∧
        (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id g2 (g.dsubst ψ)) →
      P T1 T2 (PushoutPer S RA RB RC f g))
    {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyStep S Below T1 T2 R) :
    P T1 T2 R :=
  SemTyStep.rec
    (motive_1 := fun T1 T2 R _ => P T1 T2 R)
    (motive_2 := fun T1 T2 A10 B10 A20 B20 RA RB _ => ∃ A1 B1 A2 B2,
      TySteps S T1 (.sum A1 B1) ∧ TySteps S T2 (.sum A2 B2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below B1 B10 RB ∧ P B1 B10 RB ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      SemTyStep S Below B2 B20 RB ∧ P B2 B20 RB)
    (motive_3 := fun T1 T2 A10 A20 B10 B20 RA RB _ => ∃ A1 A2 B1 B2,
      TySteps S T1 (.pi A1 B1) ∧ TySteps S T2 (.pi A2 B2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)))
    (motive_4 := fun T1 T2 A10 A20 B10 B20 RA RB _ => ∃ A1 A2 B1 B2,
      TySteps S T1 (.sigma A1 B1) ∧ TySteps S T2 (.sigma A2 B2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B1.dsubst τ).tsubst1 a) ((B10.dsubst τ).tsubst1 a) (RB.at τ a)) ∧
      (∀ {m : Nat} (τ : DSub m _) {a : Tm m 0}, RA.rel τ a a →
        SemTyStep S Below ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a) ∧
        P ((B2.dsubst τ).tsubst1 a) ((B20.dsubst τ).tsubst1 a) (RB.at τ a)))
    (motive_5 := fun T1 T2 A10 A20 a0 a1 RA _ => ∃ A1 A2 a0' a1' b0' b1',
      TySteps S T1 (.pathP A1 a0' a1') ∧ TySteps S T2 (.pathP A2 b0' b1') ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      RA.rel (DSub.single .zero) a0' a0 ∧ RA.rel (DSub.single .zero) b0' a0 ∧
      RA.rel (DSub.single .one) a1' a1 ∧ RA.rel (DSub.single .one) b1' a1)
    (motive_6 := fun T1 T2 φ G10 G20 B10 B20 e RT RB _ => ∃ φ1 G1 e1 B1 φ2 G2 e2 B2,
      cofEvalId φ1 = false ∧ cofEvalId φ2 = false ∧
      TySteps S T1 (.glue φ1 G1 e1 B1) ∧ TySteps S T2 (.glue φ2 G2 e2 B2) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ1 ↔ CofSat τ φ) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ2 ↔ CofSat τ φ) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ →
        SemTyStep S Below (G1.dsubst τ) (G10.dsubst τ) (RT.res τ) ∧
        P (G1.dsubst τ) (G10.dsubst τ) (RT.res τ)) ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ →
        SemTyStep S Below (G2.dsubst τ) (G20.dsubst τ) (RT.res τ) ∧
        P (G2.dsubst τ) (G20.dsubst τ) (RT.res τ)) ∧
      SemTyStep S Below B1 B10 RB ∧ P B1 B10 RB ∧
      SemTyStep S Below B2 B20 RB ∧ P B2 B20 RB ∧
      (∀ {m : Nat} (τ : DSub m _), CofSat τ φ →
        (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e1.dsubst τ) (e.dsubst τ) ∧
        (EquivPer (RT.res τ) (RB.res τ)).rel DSub.id (e2.dsubst τ) (e.dsubst τ)))
    (motive_7 := fun T1 T2 A10 A20 RA _ => ∃ A1 A2,
      TySteps S T1 (.list A1) ∧ TySteps S T2 (.list A2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA)
    (motive_8 := fun T1 T2 A10 A20 RA _ => ∃ A1 A2,
      TySteps S T1 (.susp A1) ∧ TySteps S T2 (.susp A2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA)
    (motive_9 := fun T1 T2 A10 A20 RA _ => ∃ A1 A2,
      TySteps S T1 (.trunc A1) ∧ TySteps S T2 (.trunc A2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA)
    (motive_10 := fun T1 T2 A10 A20 a0 a1 RA _ => ∃ A1 A2 a0' a1' b0' b1',
      TySteps S T1 (.id A1 a0' a1') ∧ TySteps S T2 (.id A2 b0' b1') ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      RA.rel DSub.id a0' a0 ∧ RA.rel DSub.id b0' a0 ∧
      RA.rel DSub.id a1' a1 ∧ RA.rel DSub.id b1' a1)
    (motive_11 := fun T1 T2 A10 A20 R10 R20 RA RR _ => ∃ A1 A2 R1 R2,
      TySteps S T1 (.quot A1 R1) ∧ TySteps S T2 (.quot A2 R2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      (∀ {m : Nat} (τ : DSub m _) {a0 a1 : Tm m 0}, RA.rel τ a0 a0 → RA.rel τ a1 a1 →
        SemTyStep S Below ((R1.dsubst τ).tsubst2 a0 a1) ((R10.dsubst τ).tsubst2 a0 a1) (RR.at τ a0 a1) ∧
        P ((R1.dsubst τ).tsubst2 a0 a1) ((R10.dsubst τ).tsubst2 a0 a1) (RR.at τ a0 a1)) ∧
      (∀ {m : Nat} (τ : DSub m _) {a0 a1 : Tm m 0}, RA.rel τ a0 a0 → RA.rel τ a1 a1 →
        SemTyStep S Below ((R2.dsubst τ).tsubst2 a0 a1) ((R20.dsubst τ).tsubst2 a0 a1) (RR.at τ a0 a1) ∧
        P ((R2.dsubst τ).tsubst2 a0 a1) ((R20.dsubst τ).tsubst2 a0 a1) (RR.at τ a0 a1)))
    (motive_12 := fun T1 T2 A10 A20 B10 B20 C10 C20 f g RA RB RC _ => ∃ A1 A2 B1 B2 C1 C2 f1 g1 f2 g2,
      TySteps S T1 (.pushout A1 B1 C1 f1 g1) ∧ TySteps S T2 (.pushout A2 B2 C2 f2 g2) ∧
      SemTyStep S Below A1 A10 RA ∧ P A1 A10 RA ∧
      SemTyStep S Below A2 A20 RA ∧ P A2 A20 RA ∧
      SemTyStep S Below B1 B10 RB ∧ P B1 B10 RB ∧
      SemTyStep S Below B2 B20 RB ∧ P B2 B20 RB ∧
      SemTyStep S Below C1 C10 RC ∧ P C1 C10 RC ∧
      SemTyStep S Below C2 C20 RC ∧ P C2 C20 RC ∧
      (ArrowPer RC RA).rel DSub.id f1 f ∧ (ArrowPer RC RA).rel DSub.id f2 f ∧
      (ArrowPer RC RB).rel DSub.id g1 g ∧ (ArrowPer RC RB).rel DSub.id g2 g)
    (fun h => hempty h)
    (fun h => hunit h)
    (fun h => hbool h)
    (fun h => hnat h)
    (fun j hj h => hu j hj h)
    (fun hs10 hs20 hA0 hB0 _ ihA0 ihB0 ihBr => hsum hs10 hs20 hA0 ihA0 hB0 ihB0 ihBr)
    (fun hs10 hs20 hA0 hB0 _ ihA0 ihB0 ihBr =>
      hpi hs10 hs20 hA0 ihA0 (fun {_} ψ {_ _} ha => ⟨hB0 ψ ha, ihB0 ψ ha⟩) ihBr)
    (fun hs10 hs20 hA0 hB0 _ ihA0 ihB0 ihBr =>
      hsigma hs10 hs20 hA0 ihA0 (fun {_} ψ {_ _} ha => ⟨hB0 ψ ha, ihB0 ψ ha⟩) ihBr)
    (fun hs10 hs20 hA0 ha00 hb00 ha10 hb10 _ ihA0 ihBr =>
      hpathP hs10 hs20 hA0 ihA0 ha00 hb00 ha10 hb10 ihBr)
    (fun hf hf10 hf20 hs10 hs20 hφ10 hφ20 hG0 hB0 he0 hF hF1 hF2 _ ihG0 ihB0 ihF ihF1 ihF2 ihBody =>
      hglue hf hf10 hf20 hs10 hs20 hφ10 hφ20 (fun ψ hψ => ⟨hG0 ψ hψ, ihG0 ψ hψ⟩) hB0 ihB0 he0
        (fun ψ hψ => ⟨hF ψ hψ, ihF ψ hψ⟩) (fun ψ hψ => ⟨hF1 ψ hψ, ihF1 ψ hψ⟩)
        (fun ψ hψ => ⟨hF2 ψ hψ, ihF2 ψ hψ⟩) ihBody)
    (fun hs10 hs20 hA0 _ ihA0 ihBr => hlist hs10 hs20 hA0 ihA0 ihBr)
    (fun h => hs1 h)
    (fun hs10 hs20 hA0 _ ihA0 ihBr => hsusp hs10 hs20 hA0 ihA0 ihBr)
    (fun hs10 hs20 hA0 _ ihA0 ihBr => htrunc hs10 hs20 hA0 ihA0 ihBr)
    (fun hs10 hs20 hA0 ha00 hb00 ha10 hb10 _ ihA0 ihBr =>
      hid hs10 hs20 hA0 ihA0 ha00 hb00 ha10 hb10 ihBr)
    (fun hs10 hs20 hA0 hR0 _ ihA0 ihR0 ihBr =>
      hquot hs10 hs20 hA0 ihA0 (fun {_} ψ {_ _ _ _} ha0 ha1 => ⟨hR0 ψ ha0 ha1, ihR0 ψ ha0 ha1⟩) ihBr)
    (fun hs10 hs20 hA0 hB0 hC0 hf10 hf20 hg10 hg20 _ ihA0 ihB0 ihC0 ihBr =>
      hpushout hs10 hs20 hA0 ihA0 hB0 ihB0 hC0 ihC0 hf10 hf20 hg10 hg20 ihBr)
    (fun hs1 hs2 hA1 hB1 hA2 hB2 ihA1 ihB1 ihA2 ihB2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hB1, ihB1, hA2, ihA2, hB2, ihB2⟩)
    (fun hs1 hs2 hA1 hA2 hB1 hB2 ihA1 ihA2 ihB1 ihB2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2,
        fun {_} τ {_} ha => ⟨hB1 τ ha, ihB1 τ ha⟩,
        fun {_} τ {_} ha => ⟨hB2 τ ha, ihB2 τ ha⟩⟩)
    (fun hs1 hs2 hA1 hA2 hB1 hB2 ihA1 ihA2 ihB1 ihB2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2,
        fun {_} τ {_} ha => ⟨hB1 τ ha, ihB1 τ ha⟩,
        fun {_} τ {_} ha => ⟨hB2 τ ha, ihB2 τ ha⟩⟩)
    (fun hs1 hs2 hA1 hA2 ha0 hb0 ha1 hb1 ihA1 ihA2 =>
      ⟨_, _, _, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2, ha0, hb0, ha1, hb1⟩)
    (fun hf1 hf2 hs1 hs2 hφ1 hφ2 hG1 hG2 hB1 hB2 he ihG1 ihG2 ihB1 ihB2 =>
      ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2,
        fun τ hτ => ⟨hG1 τ hτ, ihG1 τ hτ⟩, fun τ hτ => ⟨hG2 τ hτ, ihG2 τ hτ⟩,
        hB1, ihB1, hB2, ihB2, he⟩)
    (fun hs1 hs2 hA1 hA2 ihA1 ihA2 => ⟨_, _, hs1, hs2, hA1, ihA1, hA2, ihA2⟩)
    (fun hs1 hs2 hA1 hA2 ihA1 ihA2 => ⟨_, _, hs1, hs2, hA1, ihA1, hA2, ihA2⟩)
    (fun hs1 hs2 hA1 hA2 ihA1 ihA2 => ⟨_, _, hs1, hs2, hA1, ihA1, hA2, ihA2⟩)
    (fun hs1 hs2 hA1 hA2 ha0 hb0 ha1 hb1 ihA1 ihA2 =>
      ⟨_, _, _, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2, ha0, hb0, ha1, hb1⟩)
    (fun hs1 hs2 hA1 hA2 hR1 hR2 ihA1 ihA2 ihR1 ihR2 =>
      ⟨_, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2,
        fun {_} τ {_ _} ha0 ha1 => ⟨hR1 τ ha0 ha1, ihR1 τ ha0 ha1⟩,
        fun {_} τ {_ _} ha0 ha1 => ⟨hR2 τ ha0 ha1, ihR2 τ ha0 ha1⟩⟩)
    (fun hs1 hs2 hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2 ihA1 ihA2 ihB1 ihB2 ihC1 ihC2 =>
      ⟨_, _, _, _, _, _, _, _, _, _, hs1, hs2, hA1, ihA1, hA2, ihA2,
        hB1, ihB1, hB2, ihB2, hC1, ihC1, hC2, ihC2, hf1, hf2, hg1, hg2⟩)
    h

/-- Structural recursion on `l : Nat` building the predicative universe hierarchy. -/
def SemTyBelow (S : Sig) : ∀ (l : Nat), BelowPred l
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | l + 1, j, _ =>
      if hlt : j < l then SemTyBelow S l hlt
      else SemTyStep S (SemTyBelow S l)

/-- Semantic type equality at universe level `l`. -/
abbrev SemTyAt (S : Sig) (l : Nat) {d : Nat} (T1 T2 : Ty d 0) (R : CubPer d) : Prop :=
  SemTyStep S (SemTyBelow S l) T1 T2 R

theorem semTyBelow_eq_at {S : Sig} {l j : Nat} (hj : j < l) :
    ∀ {d : Nat} (T1 T2 : Ty d 0) (R : CubPer d),
      SemTyBelow S l hj T1 T2 R ↔ SemTyAt S j T1 T2 R := by
  induction l with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ l ih =>
    intro d T1 T2 R
    simp only [SemTyBelow]
    split
    · rename_i hlt; exact ih hlt T1 T2 R
    · rename_i hge
      have heq : j = l := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.not_lt.mp hge)
      subst heq; rfl

/-- Semantic PER for the Tarski universe `U j`. -/
def UnivPer (S : Sig) (j : Nat) {d : Nat} : CubPer d where
  rel {_} _ a1 a2 := ∃ R : CubPer _, SemTyAt S j (.el a1) (.el a2) R

theorem univPerBelow_eq_univPer {S : Sig} {l j : Nat} (hj : j < l) {d : Nat} :
    UnivPerBelow (SemTyBelow S l) j hj (d := d) = UnivPer S j (d := d) := by
  ext k ψ a1 a2
  exact ⟨fun ⟨R, h⟩ => ⟨R, (semTyBelow_eq_at hj _ _ _).mp h⟩,
         fun ⟨R, h⟩ => ⟨R, (semTyBelow_eq_at hj _ _ _).mpr h⟩⟩

@[simp] theorem univPer_res {S : Sig} {j k d : Nat} (σ : DSub k d) :
    (UnivPer S j).res σ = UnivPer S j := by
  ext m τ a1 a2; rfl

/-! ## 6. Core Universe Properties (`PerValid`, Uniqueness, Symmetry, Transitivity, Restriction, Coherent Expansion) -/

/-- Inductive invariants carried across universe levels `j < l`. -/
structure BelowProps (S : Sig) {l : Nat} (Below : BelowPred l) : Prop where
  valid : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d},
    Below hj T1 T2 R → PerValid S R
  unique_left : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T1 T3 R2 → R1 = R2
  unique_right : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T3 T2 R2 → R1 = R2
  unique_mid : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T2 T3 R2 → R1 = R2
  sym : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d},
    Below hj T1 T2 R → Below hj T2 T1 R
  trans : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T3 : Ty d 0} {R1 R2 : CubPer d},
    Below hj T1 T2 R1 → Below hj T2 T3 R2 → Below hj T1 T3 R1
  dsubst : ∀ {j : Nat} (hj : j < l) {k d : Nat} (σ : DSub k d) {T1 T2 : Ty d 0} {R : CubPer d},
    Below hj T1 T2 R → Below hj (T1.dsubst σ) (T2.dsubst σ) (R.res σ)
  coh_exp : ∀ {j : Nat} (hj : j < l) {d : Nat} {T1 T2 T1' T2' : Ty d 0} {R' : CubPer d},
    Below hj T1' T2' R' →
    (∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
      TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
      Below hj U1 (T1'.dsubst ψ) R1 ∧ Below hj U2 (T2'.dsubst ψ) R2) →
    Below hj T1 T2 R'

theorem perValid_univBelow {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) (j : Nat) (hj : j < l) {d : Nat} :
    PerValid S (UnivPerBelow Below j hj (d := d)) where
  sym := fun ⟨R, h⟩ => ⟨R, hBP.sym hj h⟩
  trans := fun ⟨R1, h1⟩ ⟨R2, h2⟩ => ⟨R1, hBP.trans hj h1 h2⟩
  res := fun σ ⟨R, h⟩ => ⟨R.res σ, hBP.dsubst hj σ h⟩
  coh_exp := fun ⟨R', h'⟩ hexp => by
    refine ⟨R', hBP.coh_exp hj h' (fun ψ => ?_)⟩
    obtain ⟨u1, u2, hs1, hs2, ⟨R1, hr1⟩, ⟨R2, hr2⟩⟩ := hexp ψ
    exact ⟨.el u1, .el u2, R1, R2, tySteps_el hs1, tySteps_el hs2, hr1, hr2⟩

theorem tySteps_det_nf_all_l {S : Sig} {d : Nat} {T T' U : Ty d 0}
    (V : ∀ {k : Nat}, Ty k 0) (h1 : TySteps S T U)
    (hall : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T.dsubst ψ) V ∧ TySteps S (T'.dsubst ψ) V)
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnf2 : ∀ W : Ty d 0, ¬ TyStep S (@V d) W) : U = V := by
  have h0 := (hall DSub.id).1; rw [Ty.dsubst_id] at h0
  exact tySteps_det_nf h1 h0 hnf1 hnf2

theorem tySteps_det_nf_all_r {S : Sig} {d : Nat} {T T' U : Ty d 0}
    (V : ∀ {k : Nat}, Ty k 0) (h2 : TySteps S T' U)
    (hall : ∀ {k : Nat} (ψ : DSub k d), TySteps S (T.dsubst ψ) V ∧ TySteps S (T'.dsubst ψ) V)
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnf2 : ∀ W : Ty d 0, ¬ TyStep S (@V d) W) : U = V := by
  have h0 := (hall DSub.id).2; rw [Ty.dsubst_id] at h0
  exact tySteps_det_nf h2 h0 hnf1 hnf2

theorem tySteps_det_nf_u_l_contra {S : Sig} {d : Nat} {T T' U : Ty d 0} {j : Nat}
    (h1 : TySteps S T U)
    (hall : ∀ {k : Nat} (ψ : DSub k d),
      (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T.dsubst ψ) (.u j1)) ∧
      (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T'.dsubst ψ) (.u j2)))
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnotu : ∀ l, U ≠ .u l) : False := by
  obtain ⟨j1, _, h0⟩ := (hall DSub.id).1; rw [Ty.dsubst_id] at h0
  exact hnotu j1 (tySteps_det_nf h1 h0 hnf1 not_tyStep_u)

theorem tySteps_det_nf_u_r_contra {S : Sig} {d : Nat} {T T' U : Ty d 0} {j : Nat}
    (h2 : TySteps S T' U)
    (hall : ∀ {k : Nat} (ψ : DSub k d),
      (∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S (T.dsubst ψ) (.u j1)) ∧
      (∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S (T'.dsubst ψ) (.u j2)))
    (hnf1 : ∀ W, ¬ TyStep S U W) (hnotu : ∀ l, U ≠ .u l) : False := by
  obtain ⟨j2, _, h0⟩ := (hall DSub.id).2; rw [Ty.dsubst_id] at h0
  exact hnotu j2 (tySteps_det_nf h2 h0 hnf1 not_tyStep_u)

theorem tySteps_det_nf_glue {S : Sig} {d : Nat} {T U G B : Ty d 0} {φ : Cof d} {e : Tm d 0}
    (h1 : TySteps S T U) (h2 : TySteps S T (.glue φ G e B))
    (hnf : ∀ W, ¬ TyStep S U W) (hf : cofEvalId φ = false) : U = .glue φ G e B :=
  tySteps_det_nf h1 h2 hnf (not_tyStep_glue hf)

scoped macro "sem_contra_l" h1:term:max hnf:term:max : tactic =>
  `(tactic| (
    first
    | (cases tySteps_det_nf_all_l (fun {_} => .empty) $h1 (by assumption) $hnf not_tyStep_empty; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .unit) $h1 (by assumption) $hnf not_tyStep_unit; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .bool) $h1 (by assumption) $hnf not_tyStep_bool; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .nat) $h1 (by assumption) $hnf not_tyStep_nat; done)
    | (exfalso; apply tySteps_det_nf_u_l_contra $h1; assumption; exact $hnf; intro _ h; cases h; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_sum; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_pi; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_sigma; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_pathP; done)
    | (cases tySteps_det_nf_glue $h1 (by assumption) $hnf (by assumption); done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_list; done)
    | (cases tySteps_det_nf_all_l (fun {_} => .s1) $h1 (by assumption) $hnf not_tyStep_s1; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_susp; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_trunc; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_id; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_quot; done)
    | (cases tySteps_det_nf $h1 (by assumption) $hnf not_tyStep_pushout; done)
  ))

scoped macro "sem_contra_r" h2:term:max hnf:term:max : tactic =>
  `(tactic| (
    first
    | (cases tySteps_det_nf_all_r (fun {_} => .empty) $h2 (by assumption) $hnf not_tyStep_empty; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .unit) $h2 (by assumption) $hnf not_tyStep_unit; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .bool) $h2 (by assumption) $hnf not_tyStep_bool; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .nat) $h2 (by assumption) $hnf not_tyStep_nat; done)
    | (exfalso; apply tySteps_det_nf_u_r_contra $h2; assumption; exact $hnf; intro _ h; cases h; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sum; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pi; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_sigma; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pathP; done)
    | (cases tySteps_det_nf_glue $h2 (by assumption) $hnf (by assumption); done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_list; done)
    | (cases tySteps_det_nf_all_r (fun {_} => .s1) $h2 (by assumption) $hnf not_tyStep_s1; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_susp; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_trunc; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_id; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_quot; done)
    | (cases tySteps_det_nf $h2 (by assumption) $hnf not_tyStep_pushout; done)
  ))

set_option maxHeartbeats 600000 in
/-- 6-part structural induction on `SemTyStep S Below`: proves validity, left/right/mid
    PER uniqueness, symmetry, and transitivity simultaneously. -/
theorem semTyStep_core {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) {d : Nat} {T1 T2 : Ty d 0} {R : CubPer d}
    (h : SemTyStep S Below T1 T2 R) :
    PerValid S R ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T1 T3 R2 → R = R2) ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T3 T2 R2 → R = R2) ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → R = R2) ∧
    SemTyStep S Below T2 T1 R ∧
    (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → SemTyStep S Below T1 T3 R) := by
  refine SemTyStep.ind
    (fun {d} T1 T2 R =>
      PerValid S R ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T1 T3 R2 → R = R2) ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T3 T2 R2 → R = R2) ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → R = R2) ∧
      SemTyStep S Below T2 T1 R ∧
      (∀ {T3 : Ty d 0} {R2 : CubPer d}, SemTyStep S Below T2 T3 R2 → SemTyStep S Below T1 T3 R))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- empty
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_empty, ?_, ?_, ?_, .empty fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | empty _ => rfl
      | _ => sem_contra_l h1 not_tyStep_empty
    · intro T3 R2 h'; cases h' with
      | empty _ => rfl
      | _ => sem_contra_r h2 not_tyStep_empty
    · intro T3 R2 h'; cases h' with
      | empty _ => rfl
      | _ => sem_contra_l h2 not_tyStep_empty
    · intro T3 R2 h'; cases h' with
      | empty h' => exact .empty fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_empty
  · -- unit
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_unit, ?_, ?_, ?_, .unit fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | unit _ => rfl
      | _ => sem_contra_l h1 not_tyStep_unit
    · intro T3 R2 h'; cases h' with
      | unit _ => rfl
      | _ => sem_contra_r h2 not_tyStep_unit
    · intro T3 R2 h'; cases h' with
      | unit _ => rfl
      | _ => sem_contra_l h2 not_tyStep_unit
    · intro T3 R2 h'; cases h' with
      | unit h' => exact .unit fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_unit
  · -- bool
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_bool, ?_, ?_, ?_, .bool fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | bool _ => rfl
      | _ => sem_contra_l h1 not_tyStep_bool
    · intro T3 R2 h'; cases h' with
      | bool _ => rfl
      | _ => sem_contra_r h2 not_tyStep_bool
    · intro T3 R2 h'; cases h' with
      | bool _ => rfl
      | _ => sem_contra_l h2 not_tyStep_bool
    · intro T3 R2 h'; cases h' with
      | bool h' => exact .bool fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_bool
  · -- nat
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_nat, ?_, ?_, ?_, .nat fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | nat _ => rfl
      | _ => sem_contra_l h1 not_tyStep_nat
    · intro T3 R2 h'; cases h' with
      | nat _ => rfl
      | _ => sem_contra_r h2 not_tyStep_nat
    · intro T3 R2 h'; cases h' with
      | nat _ => rfl
      | _ => sem_contra_l h2 not_tyStep_nat
    · intro T3 R2 h'; cases h' with
      | nat h' => exact .nat fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_nat
  · -- u
    intro d T1 T2 j hj h
    obtain ⟨j1, hj1, h1⟩ := (h DSub.id).1
    obtain ⟨j2, hj2, h2⟩ := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_univBelow hBP j hj, ?_, ?_, ?_, .u j hj fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j1', hj1', h0⟩ := (h' DSub.id).1; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h1 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj1.symm.trans hj1'; subst hEq; rfl
      | _ => sem_contra_l h1 not_tyStep_u
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j2', hj2', h0⟩ := (h' DSub.id).2; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h2 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj2.symm.trans hj2'; subst hEq; rfl
      | _ => sem_contra_r h2 not_tyStep_u
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j1', hj1', h0⟩ := (h' DSub.id).1; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h2 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj2.symm.trans hj1'; subst hEq; rfl
      | _ => sem_contra_l h2 not_tyStep_u
    · intro T3 R2 h'; cases h' with
      | u j' hj' h' =>
        obtain ⟨j1', hj1', h0⟩ := (h' DSub.id).1; rw [Ty.dsubst_id] at h0
        cases tySteps_det_nf h2 h0 not_tyStep_u not_tyStep_u
        have hEq : j = j' := hj2.symm.trans hj1'; subst hEq
        exact .u j hj fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_u
  · -- sum
    intro d T1 T2 A10 B10 A20 B20 RA RB hs10 hs20 _ ihA0 _ ihB0 hBr
    refine ⟨perValid_sum ihA0.1 ihB0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | sum hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_sum not_tyStep_sum
        rw [ihA0.2.1 hA0', ihB0.2.1 hB0']
      | _ => sem_contra_l hs10 not_tyStep_sum
    · intro T3 R2 h'; cases h' with
      | sum _ hs20' hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sum not_tyStep_sum
        rw [ihA0.2.2.1 hA0', ihB0.2.2.1 hB0']
      | _ => sem_contra_r hs20 not_tyStep_sum
    · intro T3 R2 h'; cases h' with
      | sum hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_sum not_tyStep_sum
        rw [ihA0.2.2.2.1 hA0', ihB0.2.2.2.1 hB0']
      | _ => sem_contra_l hs20 not_tyStep_sum
    · refine .sum hs20 hs10 ihA0.2.2.2.2.1 ihB0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hB1, _, hA2, _, hB2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hB2 hA1 hB1
    · intro T3 R2 h'; cases h' with
      | @sum _ _ _ _ _ _ _ RA2 RB2 hs20' hs30 hA0' hB0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sum not_tyStep_sum
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        refine .sum hs10 hs30 (ihA0.2.2.2.2.2 hA0') (ihB0.2.2.2.2.2 hB0') fun ψ => ?_
        obtain ⟨_, _, _, _, hs1, _, hA1, _, hB1, _, _, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, _, hA3, hB3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hB1 hA3 hB3
      | _ => sem_contra_l hs20 not_tyStep_sum
  · -- pi
    intro d T1 T2 A10 A20 B10 B20 RA RB hs10 hs20 _ ihA0 hB0 hBr
    have hAv : PerValid S RA := ihA0.1
    have hBv : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
      fun ha => (hB0 _ ha).2.1
    have hBeq : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
      fun ha => (hB0 _ ha).2.2.2.1 (hB0 _ (hAv.refl_right ha)).1
    refine ⟨perValid_pi hAv hBv hBeq, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ f1 f2; simp only [PiPer]
        constructor <;> intro hf m τ a1 a2 ha
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB2.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [← eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      | _ => sem_contra_l hs10 not_tyStep_pi
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 _ hs20' hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ f1 f2; simp only [PiPer]
        constructor <;> intro hf m τ a1 a2 ha
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
        · have eqB := (hB0 (DSub.comp τ ψ) ha).2.2.2.1 (hB0' (DSub.comp τ ψ) ha)
          have h0 : (RB2.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [← eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      | _ => sem_contra_r hs20 not_tyStep_pi
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ f1 f2; simp only [PiPer]
        constructor <;> intro hf m τ a1 a2 ha
        · have eqB := (hB0 (DSub.comp τ ψ) (hAv.refl_left ha)).2.2.2.2.1 (hB0' (DSub.comp τ ψ) (hAv.refl_left ha))
          have h0 : (RB.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
        · have eqB := (hB0 (DSub.comp τ ψ) (hAv.refl_left ha)).2.2.2.2.1 (hB0' (DSub.comp τ ψ) (hAv.refl_left ha))
          have h0 : (RB2.at (DSub.comp τ ψ) a1).rel DSub.id (.app (f1.dsubst τ) a1) (.app (f2.dsubst τ) a2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hf τ a1 a2 ha
          rw [← eqB] at h0; simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0
      | _ => sem_contra_l hs20 not_tyStep_pi
    · refine .pi hs20 hs10 ihA0.2.2.2.2.1 (fun {_} ψ {a1 a2} ha => ?_) (fun ψ => ?_)
      · rw [hBeq ha]; exact (hB0 ψ (hAv.sym ha)).2.2.2.2.2.1
      · obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr ψ
        exact .mk hs2 hs1 hA2 hA1 (fun {_} τ {_} ha => (hB2 τ ha).1) (fun {_} τ {_} ha => (hB1 τ ha).1)
    · intro T3 R2 h'; cases h' with
      | @pi _ _ _ _ _ _ _ RA2 RB2 hs20' hs30 hA0' hB0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pi not_tyStep_pi
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .pi hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          (fun {_} ψ {_ _} ha => (hB0 ψ ha).2.2.2.2.2.2 (hB0' ψ (hAv.refl_right ha))) (fun ψ => ?_)
        obtain ⟨_, _, _, _, hs1, _, hA1, _, _, _, hB1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hB3⟩ := hBr' ψ
        refine .mk hs1 hs3 hA1 hA3 (fun {_} τ {_} ha => (hB1 τ ha).1) (fun {_} τ {a} ha => ?_)
        have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
        have eqB : RB.at (DSub.comp τ ψ) a = RB2.at (DSub.comp τ ψ) a :=
          (hB0 (DSub.comp τ ψ) ha0).2.2.2.2.1 (hB0' (DSub.comp τ ψ) ha0)
        simpa only [FamPer.res_at, eqB] using hB3 τ ha
      | _ => sem_contra_l hs20 not_tyStep_pi
  · -- sigma
    intro d T1 T2 A10 A20 B10 B20 RA RB hs10 hs20 _ ihA0 hB0 hBr
    have hAv : PerValid S RA := ihA0.1
    have hBv : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → PerValid S (RB.at ψ a1) :=
      fun ha => (hB0 _ ha).2.1
    have hBeq : ∀ {k : Nat} {ψ : DSub k d} {a1 a2 : Tm k 0}, RA.rel ψ a1 a2 → RB.at ψ a1 = RB.at ψ a2 :=
      fun ha => (hB0 _ ha).2.2.2.1 (hB0 _ (hAv.refl_right ha)).1
    refine ⟨perValid_sigma hAv hBv hBeq, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ p1 p2; simp only [SigmaPer]
        constructor <;> rintro ⟨hf, hs⟩
        · have eqB := (hB0 ψ hf).2.2.1 (hB0' ψ hf)
          have h0 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
        · have eqB := (hB0 ψ hf).2.2.1 (hB0' ψ hf)
          have h0 : (RB2.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [← eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
      | _ => sem_contra_l hs10 not_tyStep_sigma
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 _ hs20' hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ p1 p2; simp only [SigmaPer]
        constructor <;> rintro ⟨hf, hs⟩
        · have eqB := (hB0 ψ hf).2.2.2.1 (hB0' ψ hf)
          have h0 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
        · have eqB := (hB0 ψ hf).2.2.2.1 (hB0' ψ hf)
          have h0 : (RB2.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [← eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
      | _ => sem_contra_r hs20 not_tyStep_sigma
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 hs10' _ hA0' hB0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        apply CubPer.eq_of_iff
        intro k ψ p1 p2; simp only [SigmaPer]
        constructor <;> rintro ⟨hf, hs⟩
        · have eqB := (hB0 ψ (hAv.refl_left hf)).2.2.2.2.1 (hB0' ψ (hAv.refl_left hf))
          have h0 : (RB.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
        · have eqB := (hB0 ψ (hAv.refl_left hf)).2.2.2.2.1 (hB0' ψ (hAv.refl_left hf))
          have h0 : (RB2.at ψ (.fst p1)).rel DSub.id (.snd p1) (.snd p2) := by
            simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using hs
          rw [← eqB] at h0; exact ⟨hf, by simpa only [FamPer.at_rel, DSub.id_comp, Tm.dsubst_id] using h0⟩
      | _ => sem_contra_l hs20 not_tyStep_sigma
    · refine .sigma hs20 hs10 ihA0.2.2.2.2.1 (fun {_} ψ {a1 a2} ha => ?_) (fun ψ => ?_)
      · rw [hBeq ha]; exact (hB0 ψ (hAv.sym ha)).2.2.2.2.2.1
      · obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr ψ
        exact .mk hs2 hs1 hA2 hA1 (fun {_} τ {_} ha => (hB2 τ ha).1) (fun {_} τ {_} ha => (hB1 τ ha).1)
    · intro T3 R2 h'; cases h' with
      | @sigma _ _ _ _ _ _ _ RA2 RB2 hs20' hs30 hA0' hB0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .sigma hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          (fun {_} ψ {_ _} ha => (hB0 ψ ha).2.2.2.2.2.2 (hB0' ψ (hAv.refl_right ha))) (fun ψ => ?_)
        obtain ⟨_, _, _, _, hs1, _, hA1, _, _, _, hB1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hB3⟩ := hBr' ψ
        refine .mk hs1 hs3 hA1 hA3 (fun {_} τ {_} ha => (hB1 τ ha).1) (fun {_} τ {a} ha => ?_)
        have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
        have eqB : RB.at (DSub.comp τ ψ) a = RB2.at (DSub.comp τ ψ) a :=
          (hB0 (DSub.comp τ ψ) ha0).2.2.2.2.1 (hB0' (DSub.comp τ ψ) ha0)
        simpa only [FamPer.res_at, eqB] using hB3 τ ha
      | _ => sem_contra_l hs20 not_tyStep_sigma
  · -- pathP
    intro d T1 T2 A10 A20 a0 a1 a00 a10 b00 b10 RA hs10 hs20 _ ihA0 ha00 hb00 ha10 hb10 hBr
    have hAv : PerValid S RA := ihA0.1
    refine ⟨perValid_pathP hAv, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs10' _ hA0' ha0' _ ha1' _ _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        exact pathPPer_eq hAv (hAv.trans (hAv.sym ha00) ha0') (hAv.trans (hAv.sym ha10) ha1')
      | _ => sem_contra_l hs10 not_tyStep_pathP
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 _ hs20' hA0' _ hb0' _ hb1' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        exact pathPPer_eq hAv (hAv.trans (hAv.sym hb00) hb0') (hAv.trans (hAv.sym hb10) hb1')
      | _ => sem_contra_r hs20 not_tyStep_pathP
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs10' _ hA0' hb0' _ hb1' _ _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        exact pathPPer_eq hAv (hAv.trans (hAv.sym hb00) hb0') (hAv.trans (hAv.sym hb10) hb1')
      | _ => sem_contra_l hs20 not_tyStep_pathP
    · refine .pathP hs20 hs10 ihA0.2.2.2.2.1 hb00 ha00 hb10 ha10 fun ψ => ?_
      obtain ⟨_, _, _, _, _, _, hs1, hs2, hA1, _, hA2, _, ha0, hb0, ha1, hb1⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1 hb0 ha0 hb1 ha1
    · intro T3 R2 h'; cases h' with
      | @pathP _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs20' hs30 hA0' hb0' hc0' hb1' hc1' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have ha0c0 : RA.rel (DSub.single .zero) a0 c0 := hAv.trans (hAv.sym hb00) hb0'
        have ha1c1 : RA.rel (DSub.single .one) a1 c1 := hAv.trans (hAv.sym hb10) hb1'
        refine .pathP hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          ha00 (hAv.trans hc0' (hAv.sym ha0c0)) ha10 (hAv.trans hc1' (hAv.sym ha1c1)) fun ψ => ?_
        obtain ⟨_, _, _, _, _, _, hs1, _, hA1, _, _, _, ha0, _, ha1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hc0, _, hc1⟩ := hBr' ψ
        have h0ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .zero) (c0.dsubst ψ) (a0.dsubst ψ) := by
          rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have h0 := hAv.res ψ (hAv.sym ha0c0)
          have hd : DSub.comp ψ (DSub.single .zero) = dsubExt ψ .zero := by
            have := dsubExt_comp ψ DSub.id .zero
            simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
          rwa [hd] at h0
        have h1ψ : (RA.res (DSub.lift ψ)).rel (DSub.single .one) (c1.dsubst ψ) (a1.dsubst ψ) := by
          rw [CubPer.res_rel, ← dsubExt_id, dsubExt_comp_lift, DSub.id_comp]
          have h0 := hAv.res ψ (hAv.sym ha1c1)
          have hd : DSub.comp ψ (DSub.single .one) = dsubExt ψ .one := by
            have := dsubExt_comp ψ DSub.id .one
            simpa only [dsubExt_id, DSub.comp_id, Dim.subst] using this
          rwa [hd] at h0
        have hAvψ := hAv.res_valid (DSub.lift ψ)
        exact .mk hs1 hs3 hA1 hA3 ha0 (hAvψ.trans hc0 h0ψ) ha1 (hAvψ.trans hc1 h1ψ)
      | _ => sem_contra_l hs20 not_tyStep_pathP
  · -- glue
    intro d T1 T2 G10 G20 B10 B20 φ φ10 φ20 e e10 e20 RT RB
      hf hf10 hf20 hs10 hs20 hφ10 hφ20 hG0 _ ihB0 he0 hF hF1 hF2 hBody
    have hTv : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ) :=
      fun hψ => (hF _ hψ).2.1
    have hBv : PerValid S RB := ihB0.1
    have hee : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ →
        (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e.dsubst ψ) (e.dsubst ψ) := fun hψ =>
      (perValid_equiv (hTv hψ) (hBv.res_valid _)).refl_right (he0 _ hψ).1
    refine ⟨perValid_glue hTv hBv hee, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ hf10' _ hs10' _ hφ10' _ _ hB0' he0' hF' _ _ _ =>
        cases tySteps_det_nf hs10 hs10' (not_tyStep_glue hf10) (not_tyStep_glue hf10')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ10 ψ).symm.trans (hφ10' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.1 hB0'; subst eqB
        refine gluePer_eq (fun _ => hTv) hBv hφeq hRTeq rfl (fun ψ hψ => ?_)
        have h1e := (he0 ψ hψ).1
        have h2e := (he0' ψ ((hφeq ψ).mp hψ)).1
        rw [← hRTeq ψ hψ] at h2e
        have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
        exact hEv.trans (hEv.sym h1e) h2e
      | _ => sem_contra_l hs10 (not_tyStep_glue hf10)
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ _ hf20' _ hs20' _ hφ20' _ hB0' he0' hF' _ _ _ =>
        cases tySteps_det_nf hs20 hs20' (not_tyStep_glue hf20) (not_tyStep_glue hf20')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ20 ψ).symm.trans (hφ20' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.2.1 hB0'; subst eqB
        refine gluePer_eq (fun _ => hTv) hBv hφeq hRTeq rfl (fun ψ hψ => ?_)
        have h1e := (he0 ψ hψ).2
        have h2e := (he0' ψ ((hφeq ψ).mp hψ)).2
        rw [← hRTeq ψ hψ] at h2e
        have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
        exact hEv.trans (hEv.sym h1e) h2e
      | _ => sem_contra_r hs20 (not_tyStep_glue hf20)
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ hf10' _ hs10' _ hφ10' _ _ hB0' he0' hF' _ _ _ =>
        cases tySteps_det_nf hs20 hs10' (not_tyStep_glue hf20) (not_tyStep_glue hf10')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ20 ψ).symm.trans (hφ10' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        refine gluePer_eq (fun _ => hTv) hBv hφeq hRTeq rfl (fun ψ hψ => ?_)
        have h1e := (he0 ψ hψ).2
        have h2e := (he0' ψ ((hφeq ψ).mp hψ)).1
        rw [← hRTeq ψ hψ] at h2e
        have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
        exact hEv.trans (hEv.sym h1e) h2e
      | _ => sem_contra_l hs20 (not_tyStep_glue hf20)
    · refine .glue hf hf20 hf10 hs20 hs10 hφ20 hφ10
        (fun ψ hψ => (hG0 ψ hψ).2.2.2.2.2.1) ihB0.2.2.2.2.1
        (fun ψ hψ => ⟨(he0 ψ hψ).2, (he0 ψ hψ).1⟩)
        (fun ψ hψ => (hF ψ hψ).2.2.2.2.2.1)
        (fun ψ hψ => (hF2 ψ hψ).1) (fun ψ hψ => (hF1 ψ hψ).1) (fun ψ hψ => ?_)
      obtain ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2, hG1, hG2, hB1, _, hB2, _, he⟩ :=
        hBody ψ hψ
      exact .mk hf2 hf1 hs2 hs1 hφ2 hφ1 (fun τ hτ => (hG2 τ hτ).1) (fun τ hτ => (hG1 τ hτ).1)
        hB2 hB1 (fun τ hτ => ⟨(he τ hτ).2, (he τ hτ).1⟩)
    · intro T3 R2 h'; cases h' with
      | @glue _ _ _ _ _ _ _ φ' _ _ e' _ _ RT2 RB2 _ hf20' hf30 hs20' hs30 hφ20' hφ30
          hG0' hB0' he0' hF' _ hF3' hBody' =>
        cases tySteps_det_nf hs20 hs20' (not_tyStep_glue hf20) (not_tyStep_glue hf20')
        have hφeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ ↔ CofSat ψ φ' := fun ψ =>
          (hφ20 ψ).symm.trans (hφ20' ψ)
        have hRTeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ → RT.res ψ = RT2.res ψ := fun ψ hψ =>
          (hF ψ hψ).2.2.2.2.1 (hF' ψ ((hφeq ψ).mp hψ))
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        have heeq : ∀ {k : Nat} (ψ : DSub k d), CofSat ψ φ →
            (EquivPer (RT.res ψ) (RB.res ψ)).rel DSub.id (e'.dsubst ψ) (e.dsubst ψ) := fun ψ hψ => by
          have h1e := (he0 ψ hψ).2
          have h2e := (he0' ψ ((hφeq ψ).mp hψ)).1
          rw [← hRTeq ψ hψ] at h2e
          have hEv := perValid_equiv (hTv hψ) (hBv.res_valid ψ)
          exact hEv.trans (hEv.sym h2e) h1e
        refine .glue hf hf10 hf30 hs10 hs30 hφ10
          (fun ψ => (hφ30 ψ).trans (hφeq ψ).symm)
          (fun ψ hψ => (hG0 ψ hψ).2.2.2.2.2.2 (hG0' ψ ((hφeq ψ).mp hψ)))
          (ihB0.2.2.2.2.2 hB0')
          (fun ψ hψ => ⟨(he0 ψ hψ).1, by
            have h3 := (he0' ψ ((hφeq ψ).mp hψ)).2
            rw [← hRTeq ψ hψ] at h3
            exact (perValid_equiv (hTv hψ) (hBv.res_valid ψ)).trans h3 (heeq ψ hψ)⟩)
          (fun ψ hψ => (hF ψ hψ).2.2.2.2.2.2 (hF' ψ ((hφeq ψ).mp hψ)))
          (fun ψ hψ => (hF1 ψ hψ).1)
          (fun ψ hψ => by rw [hRTeq ψ hψ]; exact hF3' ψ ((hφeq ψ).mp hψ))
          (fun ψ hψ => ?_)
        have hψ' : ¬ CofSat ψ φ' := fun h0 => hψ ((hφeq ψ).mpr h0)
        obtain ⟨_, _, _, _, _, _, _, _, hf1, _, hs1, _, hφ1, _, hG1, _, hB1, _, _, _, he⟩ := hBody ψ hψ
        obtain ⟨_, hf3, _, hs3, _, hφ3, _, hG3, _, hB3, he''⟩ := hBody' ψ hψ'
        refine .mk hf1 hf3 hs1 hs3 hφ1
          (fun τ => (hφ3 τ).trans (by rw [cofSat_dsubst, cofSat_dsubst]; exact (hφeq _).symm))
          (fun τ hτ => (hG1 τ hτ).1)
          (fun τ hτ => by
            have hτ0 : CofSat (DSub.comp τ ψ) φ := (cofSat_dsubst τ ψ φ).mp hτ
            have hτ' : CofSat τ (φ'.dsubst ψ) := (cofSat_dsubst τ ψ φ').mpr ((hφeq _).mp hτ0)
            have h3 := hG3 τ hτ'
            rwa [CubPer.res_comp, ← hRTeq _ hτ0, ← CubPer.res_comp] at h3)
          hB1 hB3 (fun τ hτ => ⟨(he τ hτ).1, ?_⟩)
        have hτ0 : CofSat (DSub.comp τ ψ) φ := (cofSat_dsubst τ ψ φ).mp hτ
        have hτ' : CofSat τ (φ'.dsubst ψ) := (cofSat_dsubst τ ψ φ').mpr ((hφeq _).mp hτ0)
        have h3 := (he'' τ hτ').2
        rw [CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp, ← hRTeq (DSub.comp τ ψ) hτ0] at h3
        rw [CubPer.res_comp, CubPer.res_comp, Tm.dsubst_comp]
        exact (perValid_equiv (hTv hτ0) (hBv.res_valid _)).trans h3 (heeq (DSub.comp τ ψ) hτ0)
      | _ => sem_contra_l hs20 (not_tyStep_glue hf20)
  · -- list
    intro d T1 T2 A10 A20 RA hs10 hs20 _ ihA0 hBr
    refine ⟨perValid_list ihA0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | list hs10' _ hA0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_list not_tyStep_list
        rw [ihA0.2.1 hA0']
      | _ => sem_contra_l hs10 not_tyStep_list
    · intro T3 R2 h'; cases h' with
      | list _ hs20' hA0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_list not_tyStep_list
        rw [ihA0.2.2.1 hA0']
      | _ => sem_contra_r hs20 not_tyStep_list
    · intro T3 R2 h'; cases h' with
      | list hs10' _ hA0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_list not_tyStep_list
        rw [ihA0.2.2.2.1 hA0']
      | _ => sem_contra_l hs20 not_tyStep_list
    · refine .list hs20 hs10 ihA0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1
    · intro T3 R2 h'; cases h' with
      | @list _ _ _ _ _ RA2 hs20' hs30 hA0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_list not_tyStep_list
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .list hs10 hs30 (ihA0.2.2.2.2.2 hA0') fun ψ => ?_
        obtain ⟨_, _, hs1, _, hA1, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hA3
      | _ => sem_contra_l hs20 not_tyStep_list
  · -- s1
    intro d T1 T2 h
    have h1 := (h DSub.id).1; have h2 := (h DSub.id).2
    rw [Ty.dsubst_id] at h1 h2
    refine ⟨perValid_s1, ?_, ?_, ?_, .s1 fun ψ => ⟨(h ψ).2, (h ψ).1⟩, ?_⟩
    · intro T3 R2 h'; cases h' with
      | s1 _ => rfl
      | _ => sem_contra_l h1 not_tyStep_s1
    · intro T3 R2 h'; cases h' with
      | s1 _ => rfl
      | _ => sem_contra_r h2 not_tyStep_s1
    · intro T3 R2 h'; cases h' with
      | s1 _ => rfl
      | _ => sem_contra_l h2 not_tyStep_s1
    · intro T3 R2 h'; cases h' with
      | s1 h' => exact .s1 fun ψ => ⟨(h ψ).1, (h' ψ).2⟩
      | _ => sem_contra_l h2 not_tyStep_s1
  · -- susp
    intro d T1 T2 A10 A20 RA hs10 hs20 _ ihA0 hBr
    refine ⟨perValid_susp ihA0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | susp hs10' _ hA0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_susp not_tyStep_susp
        rw [ihA0.2.1 hA0']
      | _ => sem_contra_l hs10 not_tyStep_susp
    · intro T3 R2 h'; cases h' with
      | susp _ hs20' hA0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_susp not_tyStep_susp
        rw [ihA0.2.2.1 hA0']
      | _ => sem_contra_r hs20 not_tyStep_susp
    · intro T3 R2 h'; cases h' with
      | susp hs10' _ hA0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_susp not_tyStep_susp
        rw [ihA0.2.2.2.1 hA0']
      | _ => sem_contra_l hs20 not_tyStep_susp
    · refine .susp hs20 hs10 ihA0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1
    · intro T3 R2 h'; cases h' with
      | @susp _ _ _ _ _ RA2 hs20' hs30 hA0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_susp not_tyStep_susp
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .susp hs10 hs30 (ihA0.2.2.2.2.2 hA0') fun ψ => ?_
        obtain ⟨_, _, hs1, _, hA1, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hA3
      | _ => sem_contra_l hs20 not_tyStep_susp
  · -- trunc
    intro d T1 T2 A10 A20 RA hs10 hs20 _ ihA0 hBr
    refine ⟨perValid_trunc ihA0.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | trunc hs10' _ hA0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_trunc not_tyStep_trunc
        rw [ihA0.2.1 hA0']
      | _ => sem_contra_l hs10 not_tyStep_trunc
    · intro T3 R2 h'; cases h' with
      | trunc _ hs20' hA0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_trunc not_tyStep_trunc
        rw [ihA0.2.2.1 hA0']
      | _ => sem_contra_r hs20 not_tyStep_trunc
    · intro T3 R2 h'; cases h' with
      | trunc hs10' _ hA0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_trunc not_tyStep_trunc
        rw [ihA0.2.2.2.1 hA0']
      | _ => sem_contra_l hs20 not_tyStep_trunc
    · refine .trunc hs20 hs10 ihA0.2.2.2.2.1 fun ψ => ?_
      obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1
    · intro T3 R2 h'; cases h' with
      | @trunc _ _ _ _ _ RA2 hs20' hs30 hA0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_trunc not_tyStep_trunc
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .trunc hs10 hs30 (ihA0.2.2.2.2.2 hA0') fun ψ => ?_
        obtain ⟨_, _, hs1, _, hA1, _, _, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3⟩ := hBr' ψ
        exact .mk hs1 hs3 hA1 hA3
      | _ => sem_contra_l hs20 not_tyStep_trunc
  · -- id
    intro d T1 T2 A10 A20 a0 a1 a00 a10 b00 b10 RA hs10 hs20 _ ihA0 ha00 hb00 ha10 hb10 hBr
    have hAv : PerValid S RA := ihA0.1
    refine ⟨perValid_id hAv, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @id _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs10' _ hA0' ha0' _ ha1' _ _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_id not_tyStep_id
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        exact idPer_eq hAv (hAv.trans (hAv.sym ha00) ha0') (hAv.trans (hAv.sym ha10) ha1')
      | _ => sem_contra_l hs10 not_tyStep_id
    · intro T3 R2 h'; cases h' with
      | @id _ _ _ _ _ c0 c1 _ _ _ _ RA2 _ hs20' hA0' _ hb0' _ hb1' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_id not_tyStep_id
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        exact idPer_eq hAv (hAv.trans (hAv.sym hb00) hb0') (hAv.trans (hAv.sym hb10) hb1')
      | _ => sem_contra_r hs20 not_tyStep_id
    · intro T3 R2 h'; cases h' with
      | @id _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs10' _ hA0' hb0' _ hb1' _ _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_id not_tyStep_id
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        exact idPer_eq hAv (hAv.trans (hAv.sym hb00) hb0') (hAv.trans (hAv.sym hb10) hb1')
      | _ => sem_contra_l hs20 not_tyStep_id
    · refine .id hs20 hs10 ihA0.2.2.2.2.1 hb00 ha00 hb10 ha10 fun ψ => ?_
      obtain ⟨_, _, _, _, _, _, hs1, hs2, hA1, _, hA2, _, ha0, hb0, ha1, hb1⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1 hb0 ha0 hb1 ha1
    · intro T3 R2 h'; cases h' with
      | @id _ _ _ _ _ c0 c1 _ _ _ _ RA2 hs20' hs30 hA0' hb0' hc0' hb1' hc1' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_id not_tyStep_id
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have ha0c0 : RA.rel DSub.id a0 c0 := hAv.trans (hAv.sym hb00) hb0'
        have ha1c1 : RA.rel DSub.id a1 c1 := hAv.trans (hAv.sym hb10) hb1'
        refine .id hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          ha00 (hAv.trans hc0' (hAv.sym ha0c0)) ha10 (hAv.trans hc1' (hAv.sym ha1c1)) fun ψ => ?_
        obtain ⟨_, _, _, _, _, _, hs1, _, hA1, _, _, _, ha0, _, ha1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hc0, _, hc1⟩ := hBr' ψ
        have h0ψ : (RA.res ψ).rel DSub.id (c0.dsubst ψ) (a0.dsubst ψ) := by
          rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res ψ (hAv.sym ha0c0)
        have h1ψ : (RA.res ψ).rel DSub.id (c1.dsubst ψ) (a1.dsubst ψ) := by
          rw [CubPer.res_rel, DSub.id_comp]; exact hAv.res ψ (hAv.sym ha1c1)
        have hAvψ := hAv.res_valid ψ
        exact .mk hs1 hs3 hA1 hA3 ha0 (hAvψ.trans hc0 h0ψ) ha1 (hAvψ.trans hc1 h1ψ)
      | _ => sem_contra_l hs20 not_tyStep_id
  · -- quot
    intro d T1 T2 A10 A20 R10 R20 RA RR hs10 hs20 _ ihA0 hR0 hBr
    have hAv : PerValid S RA := ihA0.1
    have hRv : ∀ {k : Nat} {ψ : DSub k d} {a0 a1 : Tm k 0},
        RA.rel ψ a0 a0 → RA.rel ψ a1 a1 → PerValid S (RR.at ψ a0 a1) :=
      fun ha0 ha1 => (hR0 _ ha0 ha1).2.1
    have hReq : ∀ {k : Nat} {ψ : DSub k d} {a01 a02 a11 a12 : Tm k 0},
        RA.rel ψ a01 a02 → RA.rel ψ a11 a12 → RR.at ψ a01 a11 = RR.at ψ a02 a12 :=
      fun ha0 ha1 => (hR0 _ ha0 ha1).2.2.2.1 (hR0 _ (hAv.refl_right ha0) (hAv.refl_right ha1)).1
    refine ⟨perValid_quot hAv hRv, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @quot _ _ _ _ _ _ _ RA2 RR2 hs10' _ hA0' hR0' _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_quot not_tyStep_quot
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        exact quotPer_ext hAv fun {_} ψ {_ _} ha0 ha1 => (hR0 ψ ha0 ha1).2.2.1 (hR0' ψ ha0 ha1)
      | _ => sem_contra_l hs10 not_tyStep_quot
    · intro T3 R2 h'; cases h' with
      | @quot _ _ _ _ _ _ _ RA2 RR2 _ hs20' hA0' hR0' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_quot not_tyStep_quot
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        exact quotPer_ext hAv fun {_} ψ {_ _} ha0 ha1 => (hR0 ψ ha0 ha1).2.2.2.1 (hR0' ψ ha0 ha1)
      | _ => sem_contra_r hs20 not_tyStep_quot
    · intro T3 R2 h'; cases h' with
      | @quot _ _ _ _ _ _ _ RA2 RR2 hs10' _ hA0' hR0' _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_quot not_tyStep_quot
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        exact quotPer_ext hAv fun {_} ψ {_ _} ha0 ha1 => (hR0 ψ ha0 ha1).2.2.2.2.1 (hR0' ψ ha0 ha1)
      | _ => sem_contra_l hs20 not_tyStep_quot
    · refine .quot hs20 hs10 ihA0.2.2.2.2.1 (fun {_} ψ {a01 a02 a11 a12} ha0 ha1 => ?_) (fun ψ => ?_)
      · rw [hReq ha0 ha1]; exact (hR0 ψ (hAv.sym ha0) (hAv.sym ha1)).2.2.2.2.2.1
      · obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hR1, hR2⟩ := hBr ψ
        exact .mk hs2 hs1 hA2 hA1
          (fun {_} τ {_ _} ha0 ha1 => (hR2 τ ha0 ha1).1)
          (fun {_} τ {_ _} ha0 ha1 => (hR1 τ ha0 ha1).1)
    · intro T3 R2 h'; cases h' with
      | @quot _ _ _ _ _ _ _ RA2 RR2 hs20' hs30 hA0' hR0' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_quot not_tyStep_quot
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        refine .quot hs10 hs30 (ihA0.2.2.2.2.2 hA0')
          (fun {_} ψ {_ _ _ _} ha0 ha1 =>
            (hR0 ψ ha0 ha1).2.2.2.2.2.2 (hR0' ψ (hAv.refl_right ha0) (hAv.refl_right ha1)))
          fun ψ => ?_
        obtain ⟨_, _, _, _, hs1, _, hA1, _, _, _, hR1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hR3⟩ := hBr' ψ
        refine .mk hs1 hs3 hA1 hA3
          (fun {_} τ {_ _} ha0 ha1 => (hR1 τ ha0 ha1).1)
          (fun {_} τ {a0 a1} ha0 ha1 => ?_)
        have ha0' : RA.rel (DSub.comp τ ψ) a0 a0 := (CubPer.res_rel ..).mp ha0
        have ha1' : RA.rel (DSub.comp τ ψ) a1 a1 := (CubPer.res_rel ..).mp ha1
        have eqR : RR.at (DSub.comp τ ψ) a0 a1 = RR2.at (DSub.comp τ ψ) a0 a1 :=
          (hR0 (DSub.comp τ ψ) ha0' ha1').2.2.2.2.1 (hR0' (DSub.comp τ ψ) ha0' ha1')
        simpa only [RelPer.res_at, eqR] using hR3 τ ha0 ha1
      | _ => sem_contra_l hs20 not_tyStep_quot
  · -- pushout
    intro d T1 T2 A10 A20 B10 B20 C10 C20 f g f10 g10 f20 g20 RA RB RC
      hs10 hs20 _ ihA0 _ ihB0 _ ihC0 hf10 hf20 hg10 hg20 hBr
    have hAv : PerValid S RA := ihA0.1
    have hBv : PerValid S RB := ihB0.1
    have hCv : PerValid S RC := ihC0.1
    have hCA : PerValid S (ArrowPer RC RA) := perValid_arrow hCv hAv
    have hCB : PerValid S (ArrowPer RC RB) := perValid_arrow hCv hBv
    refine ⟨perValid_pushout hAv hBv hCv, ?_, ?_, ?_, ?_, ?_⟩
    · intro T3 R2 h'; cases h' with
      | @pushout _ _ _ _ _ _ _ _ _ f' g' _ _ _ _ RA2 RB2 RC2 hs10' _ hA0' hB0' hC0' hf1' _ hg1' _ _ =>
        cases tySteps_det_nf hs10 hs10' not_tyStep_pushout not_tyStep_pushout
        have eqA : RA = RA2 := ihA0.2.1 hA0'; subst eqA
        have eqB : RB = RB2 := ihB0.2.1 hB0'; subst eqB
        have eqC : RC = RC2 := ihC0.2.1 hC0'; subst eqC
        exact pushoutPer_eq hAv hBv hCv (hCA.trans (hCA.sym hf10) hf1') (hCB.trans (hCB.sym hg10) hg1')
      | _ => sem_contra_l hs10 not_tyStep_pushout
    · intro T3 R2 h'; cases h' with
      | @pushout _ _ _ _ _ _ _ _ _ f' g' _ _ _ _ RA2 RB2 RC2 _ hs20' hA0' hB0' hC0' _ hf2' _ hg2' _ =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pushout not_tyStep_pushout
        have eqA : RA = RA2 := ihA0.2.2.1 hA0'; subst eqA
        have eqB : RB = RB2 := ihB0.2.2.1 hB0'; subst eqB
        have eqC : RC = RC2 := ihC0.2.2.1 hC0'; subst eqC
        exact pushoutPer_eq hAv hBv hCv (hCA.trans (hCA.sym hf20) hf2') (hCB.trans (hCB.sym hg20) hg2')
      | _ => sem_contra_r hs20 not_tyStep_pushout
    · intro T3 R2 h'; cases h' with
      | @pushout _ _ _ _ _ _ _ _ _ f' g' _ _ _ _ RA2 RB2 RC2 hs10' _ hA0' hB0' hC0' hf2' _ hg2' _ _ =>
        cases tySteps_det_nf hs20 hs10' not_tyStep_pushout not_tyStep_pushout
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        have eqC : RC = RC2 := ihC0.2.2.2.1 hC0'; subst eqC
        exact pushoutPer_eq hAv hBv hCv (hCA.trans (hCA.sym hf20) hf2') (hCB.trans (hCB.sym hg20) hg2')
      | _ => sem_contra_l hs20 not_tyStep_pushout
    · refine .pushout hs20 hs10 ihA0.2.2.2.2.1 ihB0.2.2.2.2.1 ihC0.2.2.2.2.1
        hf20 hf10 hg20 hg10 fun ψ => ?_
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hs1, hs2,
        hA1, _, hA2, _, hB1, _, hB2, _, hC1, _, hC2, _, hf1, hf2, hg1, hg2⟩ := hBr ψ
      exact .mk hs2 hs1 hA2 hA1 hB2 hB1 hC2 hC1 hf2 hf1 hg2 hg1
    · intro T3 R2 h'; cases h' with
      | @pushout _ _ _ _ _ _ _ _ _ f' g' _ _ _ _ RA2 RB2 RC2 hs20' hs30 hA0' hB0' hC0'
          hf2' hf3' hg2' hg3' hBr' =>
        cases tySteps_det_nf hs20 hs20' not_tyStep_pushout not_tyStep_pushout
        have eqA : RA = RA2 := ihA0.2.2.2.1 hA0'; subst eqA
        have eqB : RB = RB2 := ihB0.2.2.2.1 hB0'; subst eqB
        have eqC : RC = RC2 := ihC0.2.2.2.1 hC0'; subst eqC
        have hff' : (ArrowPer RC RA).rel DSub.id f f' := hCA.trans (hCA.sym hf20) hf2'
        have hgg' : (ArrowPer RC RB).rel DSub.id g g' := hCB.trans (hCB.sym hg20) hg2'
        refine .pushout hs10 hs30 (ihA0.2.2.2.2.2 hA0') (ihB0.2.2.2.2.2 hB0') (ihC0.2.2.2.2.2 hC0')
          hf10 (hCA.trans hf3' (hCA.sym hff')) hg10 (hCB.trans hg3' (hCB.sym hgg')) fun ψ => ?_
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hs1, _,
          hA1, _, _, _, hB1, _, _, _, hC1, _, _, _, hf1, _, hg1, _⟩ := hBr ψ
        obtain ⟨_, hs3, _, hA3, _, hB3, _, hC3, _, hf3, _, hg3⟩ := hBr' ψ
        have hfψ : (ArrowPer (RC.res ψ) (RA.res ψ)).rel DSub.id (f'.dsubst ψ) (f.dsubst ψ) := by
          rw [← arrowPer_res, CubPer.res_rel, DSub.id_comp]; exact hCA.res ψ (hCA.sym hff')
        have hgψ : (ArrowPer (RC.res ψ) (RB.res ψ)).rel DSub.id (g'.dsubst ψ) (g.dsubst ψ) := by
          rw [← arrowPer_res, CubPer.res_rel, DSub.id_comp]; exact hCB.res ψ (hCB.sym hgg')
        have hCAψ := perValid_arrow (hCv.res_valid ψ) (hAv.res_valid ψ)
        have hCBψ := perValid_arrow (hCv.res_valid ψ) (hBv.res_valid ψ)
        exact .mk hs1 hs3 hA1 hA3 hB1 hB3 hC1 hC3 hf1 (hCAψ.trans hf3 hfψ) hg1 (hCBψ.trans hg3 hgψ)
      | _ => sem_contra_l hs20 not_tyStep_pushout

/-- Cube restriction closure of `SemTyStep`, preserving top-level normal-form witness coherence. -/
theorem semTyStep_dsubst {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) {k d : Nat} (σ : DSub k d)
    {T1 T2 : Ty d 0} {R : CubPer d} (h : SemTyStep S Below T1 T2 R) :
    SemTyStep S Below (T1.dsubst σ) (T2.dsubst σ) (R.res σ) := by
  have sym : ∀ {m} {X Y : Ty m 0} {RX}, SemTyStep S Below X Y RX → SemTyStep S Below Y X RX :=
    fun x => (semTyStep_core hBP x).2.2.2.2.1
  have trans : ∀ {m} {X Y Z : Ty m 0} {RX RY},
      SemTyStep S Below X Y RX → SemTyStep S Below Y Z RY → SemTyStep S Below X Z RX :=
    fun x y => (semTyStep_core hBP x).2.2.2.2.2 y
  revert k σ
  refine SemTyStep.ind
    (fun {d} T1 T2 R => ∀ {k : Nat} (σ : DSub k d), SemTyStep S Below (T1.dsubst σ) (T2.dsubst σ) (R.res σ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _ _ _ h _ σ; rw [emptyPer_res]; exact .empty fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ h _ σ; rw [unitPer_res]; exact .unit fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ h _ σ; rw [boolPer_res]; exact .bool fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ h _ σ; rw [natPer_res]; exact .nat fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ j hj h _ σ; rw [univPerBelow_res]; exact .u j hj fun τ => by simp only [Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ihA0 _ ihB0 hBr _ σ
    rw [sumPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hB1σ, ihB1σ, hA2σ, ihA2σ, hB2σ, ihB2σ⟩ := hBr σ
    refine .sum hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (trans (trans hB1σ (ihB0 σ)) (sym hB2σ)) fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hB1, _, hA2, _, hB2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hB1 hA2 hB2
    exact .mk hs1 hs2
      (trans hA1 (sym (ihA1σ τ))) (trans hB1 (sym (ihB1σ τ)))
      (trans hA2 (sym (ihA2σ τ))) (trans hB2 (sym (ihB2σ τ)))
  · intro _ _ _ _ _ _ _ RA _ _ _ hA0 ihA0 hB0 hBr _ σ
    have hAv : PerValid S RA := (semTyStep_core hBP hA0).1
    rw [piPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, hB1σ, hB2σ⟩ := hBr σ
    refine .pi hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (fun {_} τ {a1 a2} ha => by
        have ha0 := (CubPer.res_rel ..).mp ha
        have h1 := (hB1σ τ (by rw [CubPer.res_rel]; exact hAv.refl_left ha0)).1
        have h0 := (hB0 (DSub.comp τ σ) ha0).1
        have h2 := (hB2σ τ (by rw [CubPer.res_rel]; exact hAv.refl_right ha0)).1
        rw [Ty.dsubst_comp, FamPer.res_at] at h1 h2
        rw [FamPer.res_at]
        exact trans (trans h1 h0) (sym h2))
      fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp, ← FamPer.res_comp] at hs1 hs2 hA1 hA2 hB1 hB2
    refine .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      (fun {_} ρ {a} ha => ?_) (fun {_} ρ {a} ha => ?_)
    · have h1 := (hB1 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB1σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h1 (sym hσ)
    · have h2 := (hB2 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB2σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h2 (sym hσ)
  · intro _ _ _ _ _ _ _ RA _ _ _ hA0 ihA0 hB0 hBr _ σ
    have hAv : PerValid S RA := (semTyStep_core hBP hA0).1
    rw [sigmaPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, hB1σ, hB2σ⟩ := hBr σ
    refine .sigma hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (fun {_} τ {a1 a2} ha => by
        have ha0 := (CubPer.res_rel ..).mp ha
        have h1 := (hB1σ τ (by rw [CubPer.res_rel]; exact hAv.refl_left ha0)).1
        have h0 := (hB0 (DSub.comp τ σ) ha0).1
        have h2 := (hB2σ τ (by rw [CubPer.res_rel]; exact hAv.refl_right ha0)).1
        rw [Ty.dsubst_comp, FamPer.res_at] at h1 h2
        rw [FamPer.res_at]
        exact trans (trans h1 h0) (sym h2))
      fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hB1, hB2⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp, ← FamPer.res_comp] at hs1 hs2 hA1 hA2 hB1 hB2
    refine .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      (fun {_} ρ {a} ha => ?_) (fun {_} ρ {a} ha => ?_)
    · have h1 := (hB1 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB1σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h1 (sym hσ)
    · have h2 := (hB2 ρ ha).1
      have ha' : (RA.res σ).rel (DSub.comp ρ τ) a a := by
        simpa only [CubPer.res_rel] using ha
      have hσ := (hB2σ (DSub.comp ρ τ) ha').1
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at hσ
      exact trans h2 (sym hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihA0 _ _ _ _ hBr _ σ
    rw [pathPPer_res]
    obtain ⟨_, _, _, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, ha0σ, hb0σ, ha1σ, hb1σ⟩ := hBr σ
    refine .pathP hs1σ hs2σ
      (trans (trans hA1σ (ihA0 (DSub.lift σ))) (sym hA2σ)) ha0σ hb0σ ha1σ hb1σ fun τ => ?_
    obtain ⟨_, _, _, _, _, _, hs1, hs2, hA1, _, hA2, _, ha0, hb0, ha1, hb1⟩ := hBr (DSub.comp τ σ)
    simp only [← DSub.lift_comp, ← Ty.dsubst_comp, ← Tm.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2 ha0 hb0 ha1 hb1
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ (DSub.lift τ)))) (trans hA2 (sym (ihA2σ (DSub.lift τ))))
      ha0 hb0 ha1 hb1
  · intro _ _ _ _ _ _ _ φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG0 _ ihB0 _ hF hF1 hF2 hBody _ σ
    by_cases hσφ : CofSat σ φ
    · rw [gluePer_res_true hσφ]; exact (hF σ hσφ).1
    · have hfσ : cofEvalId (Cof.dsubst σ φ) = false := (cofEvalId_dsubst_false_iff σ φ).mpr hσφ
      rw [gluePer_res_false]
      obtain ⟨_, _, _, _, _, _, _, _, hf1σ, hf2σ, hs1σ, hs2σ, hφ1σ, hφ2σ,
        hG1σ, hG2σ, hB1σ, ihB1σ, hB2σ, ihB2σ, heσ⟩ := hBody σ hσφ
      refine .glue hfσ hf1σ hf2σ hs1σ hs2σ hφ1σ hφ2σ
        (fun τ hτ => by
          have h0 := (hG0 (DSub.comp τ σ) ((cofSat_dsubst ..).mp hτ)).1
          rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← CubPer.res_comp] at h0
          exact trans (trans (hG1σ τ hτ).1 h0) (sym (hG2σ τ hτ).1))
        (trans (trans hB1σ (ihB0 σ)) (sym hB2σ))
        heσ
        (fun τ hτ => by
          rw [cofSat_dsubst] at hτ
          simpa only [Ty.dsubst_comp, CubPer.res_comp] using (hF (DSub.comp τ σ) hτ).1)
        (fun τ hτ => by
          have h1 := (hF1 (DSub.comp τ σ) ((cofSat_dsubst ..).mp hτ)).1
          rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← CubPer.res_comp] at h1
          exact trans h1 (sym (hG1σ τ hτ).1))
        (fun τ hτ => by
          have h2 := (hF2 (DSub.comp τ σ) ((cofSat_dsubst ..).mp hτ)).1
          rw [← Ty.dsubst_comp, ← Ty.dsubst_comp, ← CubPer.res_comp] at h2
          exact trans h2 (sym (hG2σ τ hτ).1))
        fun τ hτ => ?_
      have hτ0 : ¬ CofSat (DSub.comp τ σ) φ := by rwa [cofSat_dsubst] at hτ
      obtain ⟨_, _, _, _, _, _, _, _, hf1, hf2, hs1, hs2, hφ1, hφ2, hG1, hG2, hB1, _, hB2, _, he⟩ :=
        hBody (DSub.comp τ σ) hτ0
      simp only [← Ty.dsubst_comp, ← Cof.dsubst_comp, ← Tm.dsubst_comp, ← CubPer.res_comp]
        at hs1 hs2 hφ1 hφ2 hG1 hG2 hB1 hB2 he
      refine .mk hf1 hf2 hs1 hs2 hφ1 hφ2
        (fun ρ hρ => by
          have h1 := (hG1 ρ hρ).1
          have hρ' : CofSat (DSub.comp ρ τ) (Cof.dsubst σ φ) := by rwa [cofSat_dsubst] at hρ
          have hσ := (hG1σ (DSub.comp ρ τ) hρ').1
          simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hσ
          exact trans h1 (sym hσ))
        (fun ρ hρ => by
          have h2 := (hG2 ρ hρ).1
          have hρ' : CofSat (DSub.comp ρ τ) (Cof.dsubst σ φ) := by rwa [cofSat_dsubst] at hρ
          have hσ := (hG2σ (DSub.comp ρ τ) hρ').1
          simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hσ
          exact trans h2 (sym hσ))
        (trans hB1 (sym (ihB1σ τ))) (trans hB2 (sym (ihB2σ τ))) he

  · intro _ _ _ _ _ _ _ _ _ ihA0 hBr _ σ
    rw [listPer_res]
    obtain ⟨_, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ⟩ := hBr σ
    refine .list hs1σ hs2σ (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) fun τ => ?_
    obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
  · intro _ _ _ h _ σ; rw [s1Per_res]; exact .s1 fun τ => by rw [Ty.dsubst_comp, Ty.dsubst_comp]; exact h (DSub.comp τ σ)
  · intro _ _ _ _ _ _ _ _ _ ihA0 hBr _ σ
    rw [suspPer_res]
    obtain ⟨_, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ⟩ := hBr σ
    refine .susp hs1σ hs2σ (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) fun τ => ?_
    obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
  · intro _ _ _ _ _ _ _ _ _ ihA0 hBr _ σ
    rw [truncPer_res]
    obtain ⟨_, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ⟩ := hBr σ
    refine .trunc hs1σ hs2σ (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) fun τ => ?_
    obtain ⟨_, _, hs1, hs2, hA1, _, hA2, _⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihA0 _ _ _ _ hBr _ σ
    rw [idPer_res]
    obtain ⟨_, _, _, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, ha0σ, hb0σ, ha1σ, hb1σ⟩ := hBr σ
    refine .id hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ)) ha0σ hb0σ ha1σ hb1σ fun τ => ?_
    obtain ⟨_, _, _, _, _, _, hs1, hs2, hA1, _, hA2, _, ha0, hb0, ha1, hb1⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← Tm.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2 ha0 hb0 ha1 hb1
    exact .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      ha0 hb0 ha1 hb1
  · intro _ _ _ _ _ _ _ RA _ _ _ hA0 ihA0 hR0 hBr _ σ
    have hAv : PerValid S RA := (semTyStep_core hBP hA0).1
    rw [quotPer_res]
    obtain ⟨_, _, _, _, hs1σ, hs2σ, hA1σ, ihA1σ, hA2σ, ihA2σ, hR1σ, hR2σ⟩ := hBr σ
    refine .quot hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (fun {_} τ {a01 a02 a11 a12} ha0 ha1 => by
        have ha0' := (CubPer.res_rel ..).mp ha0
        have ha1' := (CubPer.res_rel ..).mp ha1
        have h1 := (hR1σ τ (by rw [CubPer.res_rel]; exact hAv.refl_left ha0')
          (by rw [CubPer.res_rel]; exact hAv.refl_left ha1')).1
        have h0 := (hR0 (DSub.comp τ σ) ha0' ha1').1
        have h2 := (hR2σ τ (by rw [CubPer.res_rel]; exact hAv.refl_right ha0')
          (by rw [CubPer.res_rel]; exact hAv.refl_right ha1')).1
        rw [Ty.dsubst_comp, RelPer.res_at] at h1 h2
        rw [RelPer.res_at]
        exact trans (trans h1 h0) (sym h2))
      fun τ => ?_
    obtain ⟨_, _, _, _, hs1, hs2, hA1, _, hA2, _, hR1, hR2⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← CubPer.res_comp, ← RelPer.res_comp] at hs1 hs2 hA1 hA2 hR1 hR2
    refine .mk hs1 hs2 (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      (fun {_} ρ {a0 a1} ha0 ha1 => ?_) (fun {_} ρ {a0 a1} ha0 ha1 => ?_)
    · have h1 := (hR1 ρ ha0 ha1).1
      have ha0' : (RA.res σ).rel (DSub.comp ρ τ) a0 a0 := by simpa only [CubPer.res_rel] using ha0
      have ha1' : (RA.res σ).rel (DSub.comp ρ τ) a1 a1 := by simpa only [CubPer.res_rel] using ha1
      have hσ := (hR1σ (DSub.comp ρ τ) ha0' ha1').1
      simp only [← Ty.dsubst_comp, ← RelPer.res_at] at hσ
      exact trans h1 (sym hσ)
    · have h2 := (hR2 ρ ha0 ha1).1
      have ha0' : (RA.res σ).rel (DSub.comp ρ τ) a0 a0 := by simpa only [CubPer.res_rel] using ha0
      have ha1' : (RA.res σ).rel (DSub.comp ρ τ) a1 a1 := by simpa only [CubPer.res_rel] using ha1
      have hσ := (hR2σ (DSub.comp ρ τ) ha0' ha1').1
      simp only [← Ty.dsubst_comp, ← RelPer.res_at] at hσ
      exact trans h2 (sym hσ)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihA0 _ ihB0 _ ihC0 _ _ _ _ hBr _ σ
    rw [pushoutPer_res]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs1σ, hs2σ,
      hA1σ, ihA1σ, hA2σ, ihA2σ, hB1σ, ihB1σ, hB2σ, ihB2σ, hC1σ, ihC1σ, hC2σ, ihC2σ,
      hf1σ, hf2σ, hg1σ, hg2σ⟩ := hBr σ
    refine .pushout hs1σ hs2σ
      (trans (trans hA1σ (ihA0 σ)) (sym hA2σ))
      (trans (trans hB1σ (ihB0 σ)) (sym hB2σ))
      (trans (trans hC1σ (ihC0 σ)) (sym hC2σ))
      hf1σ hf2σ hg1σ hg2σ fun τ => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs1, hs2,
      hA1, _, hA2, _, hB1, _, hB2, _, hC1, _, hC2, _, hf1, hf2, hg1, hg2⟩ := hBr (DSub.comp τ σ)
    simp only [← Ty.dsubst_comp, ← Tm.dsubst_comp, ← CubPer.res_comp] at hs1 hs2 hA1 hA2 hB1 hB2 hC1 hC2 hf1 hf2 hg1 hg2
    exact .mk hs1 hs2
      (trans hA1 (sym (ihA1σ τ))) (trans hA2 (sym (ihA2σ τ)))
      (trans hB1 (sym (ihB1σ τ))) (trans hB2 (sym (ihB2σ τ)))
      (trans hC1 (sym (ihC1σ τ))) (trans hC2 (sym (ihC2σ τ)))
      hf1 hf2 hg1 hg2

/-- Coherent head expansion closure for `SemTyStep S Below`, by structural induction on the target `h'`. -/
theorem semTyStep_coh_exp {S : Sig} {l : Nat} {Below : BelowPred l}
    (hBP : BelowProps S Below) {d : Nat} {T1 T2 T1' T2' : Ty d 0} {R' : CubPer d}
    (h' : SemTyStep S Below T1' T2' R')
    (hexp : ∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
      TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
      SemTyStep S Below U1 (T1'.dsubst ψ) R1 ∧ SemTyStep S Below U2 (T2'.dsubst ψ) R2) :
    SemTyStep S Below T1 T2 R' := by
  have sym : ∀ {m} {X Y : Ty m 0} {RX}, SemTyStep S Below X Y RX → SemTyStep S Below Y X RX :=
    fun x => (semTyStep_core hBP x).2.2.2.2.1
  have trans : ∀ {m} {X Y Z : Ty m 0} {RX RY},
      SemTyStep S Below X Y RX → SemTyStep S Below Y Z RY → SemTyStep S Below X Z RX :=
    fun x y => (semTyStep_core hBP x).2.2.2.2.2 y
  have dsubst : ∀ {m k} (σ : DSub m k) {X Y : Ty k 0} {RX},
      SemTyStep S Below X Y RX → SemTyStep S Below (X.dsubst σ) (Y.dsubst σ) (RX.res σ) :=
    fun {_ _} σ {_ _ _} x => semTyStep_dsubst hBP σ x
  revert T1 T2
  refine SemTyStep.ind
    (fun {d} T1' T2' R' => ∀ {T1 T2 : Ty d 0},
      (∀ {k : Nat} (ψ : DSub k d), ∃ U1 U2 R1 R2,
        TySteps S (T1.dsubst ψ) U1 ∧ TySteps S (T2.dsubst ψ) U2 ∧
        SemTyStep S Below U1 (T1'.dsubst ψ) R1 ∧ SemTyStep S Below U2 (T2'.dsubst ψ) R2) →
      SemTyStep S Below T1 T2 R')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h'
  · -- empty
    intro d T1' T2' h T1 T2 hexp
    refine .empty fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .empty := by
      cases h1 with
      | empty h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_empty
    have hu2 : TySteps S U2 .empty := by
      cases h2 with
      | empty h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_empty
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- unit
    intro d T1' T2' h T1 T2 hexp
    refine .unit fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .unit := by
      cases h1 with
      | unit h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_unit
    have hu2 : TySteps S U2 .unit := by
      cases h2 with
      | unit h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_unit
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- bool
    intro d T1' T2' h T1 T2 hexp
    refine .bool fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .bool := by
      cases h1 with
      | bool h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_bool
    have hu2 : TySteps S U2 .bool := by
      cases h2 with
      | bool h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_bool
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- nat
    intro d T1' T2' h T1 T2 hexp
    refine .nat fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .nat := by
      cases h1 with
      | nat h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_nat
    have hu2 : TySteps S U2 .nat := by
      cases h2 with
      | nat h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_nat
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- u
    intro d T1' T2' j hj h T1 T2 hexp
    refine .u j hj fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨⟨j1', hj1', ht1⟩, ⟨j2', hj2', ht2⟩⟩ := h ψ
    have hu1 : ∃ j1 : Lvl, j1.eval0 = j ∧ TySteps S U1 (.u j1) := by
      cases h1 with
      | u j' _ h' =>
        obtain ⟨j1, hj1, h0⟩ := (h' DSub.id).1
        obtain ⟨j1'', hj1'', h0'⟩ := (h' DSub.id).2
        rw [Ty.dsubst_id] at h0 h0'
        cases tySteps_det_nf ht1 h0' not_tyStep_u not_tyStep_u
        exact ⟨j1, hj1.trans (hj1''.symm.trans hj1'), h0⟩
      | _ => sem_contra_r ht1 not_tyStep_u
    have hu2 : ∃ j2 : Lvl, j2.eval0 = j ∧ TySteps S U2 (.u j2) := by
      cases h2 with
      | u j' _ h' =>
        obtain ⟨j2, hj2, h0⟩ := (h' DSub.id).1
        obtain ⟨j2'', hj2'', h0'⟩ := (h' DSub.id).2
        rw [Ty.dsubst_id] at h0 h0'
        cases tySteps_det_nf ht2 h0' not_tyStep_u not_tyStep_u
        exact ⟨j2, hj2.trans (hj2''.symm.trans hj2'), h0⟩
      | _ => sem_contra_r ht2 not_tyStep_u
    obtain ⟨j1, hj1, hsu1⟩ := hu1
    obtain ⟨j2, hj2, hsu2⟩ := hu2
    exact ⟨⟨j1, hj1, hs1.trans hsu1⟩, ⟨j2, hj2, hs2.trans hsu2⟩⟩
  · -- sum
    intro d T1' T2' A10' B10' A20' B20' RA RB hs10' hs20' hA0' _ hB0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' B' : Ty k 0} {RA' RB' RU : CubPer k},
        TySteps S V (.sum A' B') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') → (∃ Y, SemTyStep S Below B' Y RB') →
        ∃ A B, TySteps S U (.sum A B) ∧ SemTyStep S Below A A' RA' ∧ SemTyStep S Below B B' RB' := by
      intro k U V A' B' RA' RB' RU hv huv ⟨X, hAX⟩ ⟨Y, hBY⟩
      cases huv with
      | sum hu hv' hA hB _ =>
        cases tySteps_det_nf hv hv' not_tyStep_sum not_tyStep_sum
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        have eqB := (semTyStep_core hBP hB).2.2.2.1 hBY
        rw [eqA] at hA; rw [eqB] at hB
        exact ⟨_, _, hu, hA, hB⟩
      | _ => sem_contra_r hv not_tyStep_sum
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, hu10, hA10, hB10⟩ := hstep hs10' h10 ⟨_, hA0'⟩ ⟨_, hB0'⟩
    obtain ⟨A20, B20, hu20, hA20, hB20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩ ⟨_, sym hB0'⟩
    refine .sum (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) (trans (trans hB10 hB0') (sym hB20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', B1', A2', B2', ht1, ht2, hA1', _, hB1', _, hA2', _, hB2', _⟩ := hBr' ψ
    obtain ⟨A1, B1, hu1, hA1, hB1⟩ := hstep ht1 h1 ⟨_, hA1'⟩ ⟨_, hB1'⟩
    obtain ⟨A2, B2, hu2, hA2, hB2⟩ := hstep ht2 h2 ⟨_, hA2'⟩ ⟨_, hB2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hB1 hB1') (sym (dsubst ψ hB10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (trans (trans hB2 hB2') (sym (dsubst ψ hB20)))
  · -- pi
    intro d T1' T2' A10' A20' B10' B20' RA RB hs10' hs20' hA0' _ hB0' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {B' : Ty k 1} {RA' : CubPer k} {RB' : FamPer k} {RU : CubPer k},
        TySteps S V (.pi A' B') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
          ∃ Y, SemTyStep S Below ((B'.dsubst τ).tsubst1 a) Y (RB'.at τ a)) →
        ∃ A B, TySteps S U (.pi A B) ∧ SemTyStep S Below A A' RA' ∧
          (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
            SemTyStep S Below ((B.dsubst τ).tsubst1 a) ((B'.dsubst τ).tsubst1 a) (RB'.at τ a)) := by
      intro k U V A' B' RA' RB' RU hv huv ⟨X, hAX⟩ hBY
      cases huv with
      | @pi _ _ _ _ _ _ _ RA1 RB1 hu hv' hA hB _ =>
        cases tySteps_det_nf hv hv' not_tyStep_pi not_tyStep_pi
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        refine ⟨_, _, hu, hA, fun {_} τ {a} ha => ?_⟩
        obtain ⟨Y, hY⟩ := hBY τ ha
        have h1b := hB τ ha
        have eqB := (semTyStep_core hBP h1b).2.2.2.1 hY
        rwa [eqB] at h1b
      | _ => sem_contra_r hv not_tyStep_pi
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, hu10, hA10, hB10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
      (fun {_} τ {_} ha => ⟨_, (hB0' τ ha).1⟩)
    obtain ⟨A20, B20, hu20, hA20, hB20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
      (fun {_} τ {_} ha => ⟨_, sym (hB0' τ ha).1⟩)
    refine .pi (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (fun {_} ψ {a1 a2} ha =>
        trans (trans (hB10 ψ (hAv.refl_left ha)) (hB0' ψ ha).1) (sym (hB20 ψ (hAv.refl_right ha))))
      fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', B1', B2', ht1, ht2, hA1', _, hA2', _, hB1', hB2'⟩ := hBr' ψ
    obtain ⟨A1, B1, hu1, hA1, hB1⟩ := hstep ht1 h1 ⟨_, hA1'⟩ (fun {_} τ {_} ha => ⟨_, (hB1' τ ha).1⟩)
    obtain ⟨A2, B2, hu2, hA2, hB2⟩ := hstep ht2 h2 ⟨_, hA2'⟩ (fun {_} τ {_} ha => ⟨_, (hB2' τ ha).1⟩)
    refine .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (fun {_} τ {a} ha => ?_) (fun {_} τ {a} ha => ?_)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB10 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB1 τ ha) (hB1' τ ha).1) (sym h0)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB20 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB2 τ ha) (hB2' τ ha).1) (sym h0)
  · -- sigma
    intro d T1' T2' A10' A20' B10' B20' RA RB hs10' hs20' hA0' _ hB0' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {B' : Ty k 1} {RA' : CubPer k} {RB' : FamPer k} {RU : CubPer k},
        TySteps S V (.sigma A' B') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
          ∃ Y, SemTyStep S Below ((B'.dsubst τ).tsubst1 a) Y (RB'.at τ a)) →
        ∃ A B, TySteps S U (.sigma A B) ∧ SemTyStep S Below A A' RA' ∧
          (∀ {m : Nat} (τ : DSub m k) {a : Tm m 0}, RA'.rel τ a a →
            SemTyStep S Below ((B.dsubst τ).tsubst1 a) ((B'.dsubst τ).tsubst1 a) (RB'.at τ a)) := by
      intro k U V A' B' RA' RB' RU hv huv ⟨X, hAX⟩ hBY
      cases huv with
      | @sigma _ _ _ _ _ _ _ RA1 RB1 hu hv' hA hB _ =>
        cases tySteps_det_nf hv hv' not_tyStep_sigma not_tyStep_sigma
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        refine ⟨_, _, hu, hA, fun {_} τ {a} ha => ?_⟩
        obtain ⟨Y, hY⟩ := hBY τ ha
        have h1b := hB τ ha
        have eqB := (semTyStep_core hBP h1b).2.2.2.1 hY
        rwa [eqB] at h1b
      | _ => sem_contra_r hv not_tyStep_sigma
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, hu10, hA10, hB10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
      (fun {_} τ {_} ha => ⟨_, (hB0' τ ha).1⟩)
    obtain ⟨A20, B20, hu20, hA20, hB20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
      (fun {_} τ {_} ha => ⟨_, sym (hB0' τ ha).1⟩)
    refine .sigma (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (fun {_} ψ {a1 a2} ha =>
        trans (trans (hB10 ψ (hAv.refl_left ha)) (hB0' ψ ha).1) (sym (hB20 ψ (hAv.refl_right ha))))
      fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', B1', B2', ht1, ht2, hA1', _, hA2', _, hB1', hB2'⟩ := hBr' ψ
    obtain ⟨A1, B1, hu1, hA1, hB1⟩ := hstep ht1 h1 ⟨_, hA1'⟩ (fun {_} τ {_} ha => ⟨_, (hB1' τ ha).1⟩)
    obtain ⟨A2, B2, hu2, hA2, hB2⟩ := hstep ht2 h2 ⟨_, hA2'⟩ (fun {_} τ {_} ha => ⟨_, (hB2' τ ha).1⟩)
    refine .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (fun {_} τ {a} ha => ?_) (fun {_} τ {a} ha => ?_)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB10 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB1 τ ha) (hB1' τ ha).1) (sym h0)
    · have ha0 : RA.rel (DSub.comp τ ψ) a a := (CubPer.res_rel ..).mp ha
      have h0 := hB20 (DSub.comp τ ψ) ha0
      simp only [← Ty.dsubst_comp, ← FamPer.res_at] at h0
      exact trans (trans (hB2 τ ha) (hB2' τ ha).1) (sym h0)
  · -- pathP
    intro d T1' T2' A10' A20' a0 a1 a00' a10' b00' b10' RA hs10' hs20' hA0' _ ha00' hb00' ha10' hb10' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V : Ty k 0} {A' : Ty (k + 1) 0} {u0' u1' : Tm k 0}
        {RA' : CubPer (k + 1)} {RU : CubPer k},
        TySteps S V (.pathP A' u0' u1') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A u0 u1, TySteps S U (.pathP A u0 u1) ∧ SemTyStep S Below A A' RA' ∧
          RA'.rel (DSub.single .zero) u0 u0' ∧ RA'.rel (DSub.single .one) u1 u1' := by
      intro k U V A' u0' u1' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | @pathP _ _ _ _ _ _ _ _ _ _ _ RA1 hu hv' hA hp0 h''0 hp1 h''1 _ =>
        cases tySteps_det_nf hv hv' not_tyStep_pathP not_tyStep_pathP
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        have hAv' := (semTyStep_core hBP hA).1
        exact ⟨_, _, _, hu, hA, hAv'.trans hp0 (hAv'.sym h''0), hAv'.trans hp1 (hAv'.sym h''1)⟩
      | _ => sem_contra_r hv not_tyStep_pathP
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, a00, a10, hu10, hA10, ha00, ha10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, b00, b10, hu20, hA20, hb00, hb10⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .pathP (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (hAv.trans ha00 ha00') (hAv.trans hb00 hb00')
      (hAv.trans ha10 ha10') (hAv.trans hb10 hb10') fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', a0', a1', b0', b1', ht1, ht2, hA1', _, hA2', _, ha0', hb0', ha1', hb1'⟩ := hBr' ψ
    obtain ⟨A1, a0p, a1p, hu1, hA1, ha0p, ha1p⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, b0p, b1p, hu2, hA2, hb0p, hb1p⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    have hAvψ := hAv.res_valid (DSub.lift ψ)
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst (DSub.lift ψ) hA10)))
      (trans (trans hA2 hA2') (sym (dsubst (DSub.lift ψ) hA20)))
      (hAvψ.trans ha0p ha0') (hAvψ.trans hb0p hb0')
      (hAvψ.trans ha1p ha1') (hAvψ.trans hb1p hb1')
  · -- glue
    intro d T1' T2' G10' G20' B10' B20' φ φ10' φ20' e e10' e20' RT RB
      hf hf10' hf20' hs10' hs20' hφ10' hφ20' hG0' hB0' _ he0' hF' hF1' hF2' hBody' T1 T2 hexp
    have hTv : ∀ {k : Nat} {ψ : DSub k d}, CofSat ψ φ → PerValid S (RT.res ψ) :=
      fun hψ => (semTyStep_core hBP (hF' _ hψ).1).1
    have hBv : PerValid S RB := (semTyStep_core hBP hB0').1
    have hstep : ∀ {k : Nat} {U V G' B' : Ty k 0} {φ' φv : Cof k} {ev e' : Tm k 0}
        {RT' RB' RU : CubPer k},
        cofEvalId φv = false →
        TySteps S V (.glue φv G' ev B') →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φv ↔ CofSat τ φ') →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' → ∃ X, SemTyStep S Below (G'.dsubst τ) X (RT'.res τ)) →
        (∃ Y, SemTyStep S Below B' Y RB') →
        (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' →
          (EquivPer (RT'.res τ) (RB'.res τ)).rel DSub.id (ev.dsubst τ) (e'.dsubst τ)) →
        SemTyStep S Below U V RU →
        ∃ φu Gu eu Bu, cofEvalId φu = false ∧ TySteps S U (.glue φu Gu eu Bu) ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φu ↔ CofSat τ φ') ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' →
            SemTyStep S Below (Gu.dsubst τ) (G'.dsubst τ) (RT'.res τ)) ∧
          SemTyStep S Below Bu B' RB' ∧
          (∀ {m : Nat} (τ : DSub m k), CofSat τ φ' →
            (EquivPer (RT'.res τ) (RB'.res τ)).rel DSub.id (eu.dsubst τ) (e'.dsubst τ)) := by
      intro k U V G' B' φ' φv ev e' RT' RB' RU hfv hv hφv hGX ⟨Y, hBY⟩ hev huv
      cases huv with
      | @glue _ _ _ _ _ _ _ φa _ _ ea _ _ RTa RBa _ hfa1 hfa2 hu hv' hφa1 hφa2 hGa hBa hea _ _ _ _ =>
        cases tySteps_det_nf hv hv' (not_tyStep_glue hfv) (not_tyStep_glue hfa2)
        have hφa : ∀ {m : Nat} (τ : DSub m k), CofSat τ φa ↔ CofSat τ φ' := fun τ =>
          (hφa2 τ).symm.trans (hφv τ)
        have eqB : RBa = RB' := (semTyStep_core hBP hBa).2.2.2.1 hBY
        subst eqB
        have hBv' := (semTyStep_core hBP hBa).1
        refine ⟨_, _, _, _, hfa1, hu, fun τ => (hφa1 τ).trans (hφa τ),
          fun τ hτ => ?_, hBa, fun τ hτ => ?_⟩
        · obtain ⟨X, hX⟩ := hGX τ hτ
          have h0 := hGa τ ((hφa τ).mpr hτ)
          have eqT := (semTyStep_core hBP h0).2.2.2.1 hX
          rwa [eqT] at h0
        · obtain ⟨X, hX⟩ := hGX τ hτ
          have h0 := hGa τ ((hφa τ).mpr hτ)
          have eqT := (semTyStep_core hBP h0).2.2.2.1 hX
          have ⟨he1a, he2a⟩ := hea τ ((hφa τ).mpr hτ)
          rw [eqT] at he1a he2a
          have hTvτ : PerValid S (RT'.res τ) := (semTyStep_core hBP hX).1
          have hEv := perValid_equiv hTvτ (hBv'.res_valid τ)
          exact hEv.trans he1a (hEv.trans (hEv.sym he2a) (hev τ hτ))
      | _ => sem_contra_r hv (not_tyStep_glue hfv)
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨φ10, G10, e10, B10, hf10, hu10, hφ10, hG10, hB10, he10⟩ :=
      hstep hf10' hs10' hφ10' (fun ψ hψ => ⟨_, (hG0' ψ hψ).1⟩) ⟨_, hB0'⟩ (fun ψ hψ => (he0' ψ hψ).1) h10
    obtain ⟨φ20, G20, e20, B20, hf20, hu20, hφ20, hG20, hB20, he20⟩ :=
      hstep hf20' hs20' hφ20' (fun ψ hψ => ⟨_, sym (hG0' ψ hψ).1⟩) ⟨_, sym hB0'⟩ (fun ψ hψ => (he0' ψ hψ).2) h20
    refine .glue hf hf10 hf20 (hs1u0.trans hu10) (hs2u0.trans hu20) hφ10 hφ20
      (fun ψ hψ => trans (trans (hG10 ψ hψ) (hG0' ψ hψ).1) (sym (hG20 ψ hψ)))
      (trans (trans hB10 hB0') (sym hB20))
      (fun ψ hψ => ⟨he10 ψ hψ, he20 ψ hψ⟩)
      (fun ψ hψ => (hF' ψ hψ).2 fun τ => by
        obtain ⟨U1, U2, R1, R2, hs1, hs2, h1, h2⟩ := hexp (DSub.comp τ ψ)
        rw [← Ty.dsubst_comp] at hs1 hs2 h1 h2
        exact ⟨U1, U2, R1, R2, hs1, hs2, h1, h2⟩)
      (fun ψ hψ => (hF1' ψ hψ).2 fun τ => by
        obtain ⟨U1, _, R1, _, hs1, _, h1, _⟩ := hexp (DSub.comp τ ψ)
        rw [← Ty.dsubst_comp] at hs1 h1
        have hτφ := cofSat_mono τ ψ φ hψ
        have hg := hG10 (DSub.comp τ ψ) hτφ
        rw [← Ty.dsubst_comp, ← Ty.dsubst_comp] at hg
        exact ⟨U1, (G10.dsubst ψ).dsubst τ, R1, _, hs1, .refl, h1, hg⟩)
      (fun ψ hψ => (hF2' ψ hψ).2 fun τ => by
        obtain ⟨_, U2, _, R2, _, hs2, _, h2⟩ := hexp (DSub.comp τ ψ)
        rw [← Ty.dsubst_comp] at hs2 h2
        have hτφ := cofSat_mono τ ψ φ hψ
        have hg := hG20 (DSub.comp τ ψ) hτφ
        rw [← Ty.dsubst_comp, ← Ty.dsubst_comp] at hg
        exact ⟨U2, (G20.dsubst ψ).dsubst τ, R2, _, hs2, .refl, h2, hg⟩)
      fun ψ hψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨φ1', G1', e1', B1', φ2', G2', e2', B2', hf1', hf2', ht1, ht2,
      hφ1', hφ2', hG1', hG2', hB1', _, hB2', _, he'⟩ := hBody' ψ hψ
    obtain ⟨φ1, G1, e1, B1, hf1, hu1, hφ1, hG1, hB1, he1⟩ :=
      hstep hf1' ht1 hφ1' (fun τ hτ => ⟨_, (hG1' τ hτ).1⟩) ⟨_, hB1'⟩ (fun τ hτ => (he' τ hτ).1) h1
    obtain ⟨φ2, G2, e2, B2, hf2, hu2, hφ2, hG2, hB2, he2⟩ :=
      hstep hf2' ht2 hφ2' (fun τ hτ => ⟨_, (hG2' τ hτ).1⟩) ⟨_, hB2'⟩ (fun τ hτ => (he' τ hτ).2) h2
    refine .mk hf1 hf2 (hs1.trans hu1) (hs2.trans hu2) hφ1 hφ2
      (fun τ hτ => by
        have hg := hG10 (DSub.comp τ ψ) ((cofSat_dsubst ..).mp hτ)
        simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hg
        exact trans (trans (hG1 τ hτ) (hG1' τ hτ).1) (sym hg))
      (fun τ hτ => by
        have hg := hG20 (DSub.comp τ ψ) ((cofSat_dsubst ..).mp hτ)
        simp only [← Ty.dsubst_comp, ← CubPer.res_comp] at hg
        exact trans (trans (hG2 τ hτ) (hG2' τ hτ).1) (sym hg))
      (trans (trans hB1 hB1') (sym (dsubst ψ hB10)))
      (trans (trans hB2 hB2') (sym (dsubst ψ hB20)))
      (fun τ hτ => ⟨he1 τ hτ, he2 τ hτ⟩)

  · -- list
    intro d T1' T2' A10' A20' RA hs10' hs20' hA0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {RA' RU : CubPer k},
        TySteps S V (.list A') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A, TySteps S U (.list A) ∧ SemTyStep S Below A A' RA' := by
      intro k U V A' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | list hu hv' hA _ =>
        cases tySteps_det_nf hv hv' not_tyStep_list not_tyStep_list
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        rw [eqA] at hA
        exact ⟨_, hu, hA⟩
      | _ => sem_contra_r hv not_tyStep_list
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, hu10, hA10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, hu20, hA20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .list (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', ht1, ht2, hA1', _, hA2', _⟩ := hBr' ψ
    obtain ⟨A1, hu1, hA1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, hu2, hA2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
  · -- s1
    intro d T1' T2' h T1 T2 hexp
    refine .s1 fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    have ⟨ht1, ht2⟩ := h ψ
    have hu1 : TySteps S U1 .s1 := by
      cases h1 with
      | s1 h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht1 not_tyStep_s1
    have hu2 : TySteps S U2 .s1 := by
      cases h2 with
      | s1 h' => have h0 := (h' DSub.id).1; rwa [Ty.dsubst_id] at h0
      | _ => sem_contra_r ht2 not_tyStep_s1
    exact ⟨hs1.trans hu1, hs2.trans hu2⟩
  · -- susp
    intro d T1' T2' A10' A20' RA hs10' hs20' hA0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {RA' RU : CubPer k},
        TySteps S V (.susp A') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A, TySteps S U (.susp A) ∧ SemTyStep S Below A A' RA' := by
      intro k U V A' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | susp hu hv' hA _ =>
        cases tySteps_det_nf hv hv' not_tyStep_susp not_tyStep_susp
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        rw [eqA] at hA
        exact ⟨_, hu, hA⟩
      | _ => sem_contra_r hv not_tyStep_susp
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, hu10, hA10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, hu20, hA20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .susp (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', ht1, ht2, hA1', _, hA2', _⟩ := hBr' ψ
    obtain ⟨A1, hu1, hA1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, hu2, hA2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
  · -- trunc
    intro d T1' T2' A10' A20' RA hs10' hs20' hA0' _ hBr' T1 T2 hexp
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {RA' RU : CubPer k},
        TySteps S V (.trunc A') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A, TySteps S U (.trunc A) ∧ SemTyStep S Below A A' RA' := by
      intro k U V A' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | trunc hu hv' hA _ =>
        cases tySteps_det_nf hv hv' not_tyStep_trunc not_tyStep_trunc
        have eqA := (semTyStep_core hBP hA).2.2.2.1 hAX
        rw [eqA] at hA
        exact ⟨_, hu, hA⟩
      | _ => sem_contra_r hv not_tyStep_trunc
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, hu10, hA10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, hu20, hA20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .trunc (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20)) fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', ht1, ht2, hA1', _, hA2', _⟩ := hBr' ψ
    obtain ⟨A1, hu1, hA1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, hu2, hA2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
  · -- id
    intro d T1' T2' A10' A20' a0 a1 a00' a10' b00' b10' RA hs10' hs20' hA0' _ ha00' hb00' ha10' hb10' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {u0' u1' : Tm k 0}
        {RA' RU : CubPer k},
        TySteps S V (.id A' u0' u1') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        ∃ A u0 u1, TySteps S U (.id A u0 u1) ∧ SemTyStep S Below A A' RA' ∧
          RA'.rel DSub.id u0 u0' ∧ RA'.rel DSub.id u1 u1' := by
      intro k U V A' u0' u1' RA' RU hv huv ⟨X, hAX⟩
      cases huv with
      | @id _ _ _ _ _ _ _ _ _ _ _ RA1 hu hv' hA hp0 h''0 hp1 h''1 _ =>
        cases tySteps_det_nf hv hv' not_tyStep_id not_tyStep_id
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        have hAv' := (semTyStep_core hBP hA).1
        exact ⟨_, _, _, hu, hA, hAv'.trans hp0 (hAv'.sym h''0), hAv'.trans hp1 (hAv'.sym h''1)⟩
      | _ => sem_contra_r hv not_tyStep_id
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, a00, a10, hu10, hA10, ha00, ha10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
    obtain ⟨A20, b00, b10, hu20, hA20, hb00, hb10⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
    refine .id (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (hAv.trans ha00 ha00') (hAv.trans hb00 hb00')
      (hAv.trans ha10 ha10') (hAv.trans hb10 hb10') fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', a0', a1', b0', b1', ht1, ht2, hA1', _, hA2', _, ha0', hb0', ha1', hb1'⟩ := hBr' ψ
    obtain ⟨A1, a0p, a1p, hu1, hA1, ha0p, ha1p⟩ := hstep ht1 h1 ⟨_, hA1'⟩
    obtain ⟨A2, b0p, b1p, hu2, hA2, hb0p, hb1p⟩ := hstep ht2 h2 ⟨_, hA2'⟩
    have hAvψ := hAv.res_valid ψ
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (hAvψ.trans ha0p ha0') (hAvψ.trans hb0p hb0')
      (hAvψ.trans ha1p ha1') (hAvψ.trans hb1p hb1')
  · -- quot
    intro d T1' T2' A10' A20' R10' R20' RA RR hs10' hs20' hA0' _ hR0' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hstep : ∀ {k : Nat} {U V A' : Ty k 0} {R' : Ty k 2} {RA' : CubPer k} {RR' : RelPer k} {RU : CubPer k},
        TySteps S V (.quot A' R') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        (∀ {m : Nat} (τ : DSub m k) {a0 a1 : Tm m 0}, RA'.rel τ a0 a0 → RA'.rel τ a1 a1 →
          ∃ Y, SemTyStep S Below ((R'.dsubst τ).tsubst2 a0 a1) Y (RR'.at τ a0 a1)) →
        ∃ A R, TySteps S U (.quot A R) ∧ SemTyStep S Below A A' RA' ∧
          (∀ {m : Nat} (τ : DSub m k) {a0 a1 : Tm m 0}, RA'.rel τ a0 a0 → RA'.rel τ a1 a1 →
            SemTyStep S Below ((R.dsubst τ).tsubst2 a0 a1) ((R'.dsubst τ).tsubst2 a0 a1) (RR'.at τ a0 a1)) := by
      intro k U V A' R' RA' RR' RU hv huv ⟨X, hAX⟩ hRY
      cases huv with
      | @quot _ _ _ _ _ _ _ RA1 RR1 hu hv' hA hR _ =>
        cases tySteps_det_nf hv hv' not_tyStep_quot not_tyStep_quot
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        subst eqA
        refine ⟨_, _, hu, hA, fun {_} τ {a0 a1} ha0 ha1 => ?_⟩
        obtain ⟨Y, hY⟩ := hRY τ ha0 ha1
        have h1r := hR τ ha0 ha1
        have eqR := (semTyStep_core hBP h1r).2.2.2.1 hY
        rwa [eqR] at h1r
      | _ => sem_contra_r hv not_tyStep_quot
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, R10, hu10, hA10, hR10⟩ := hstep hs10' h10 ⟨_, hA0'⟩
      (fun {_} τ {_ _} ha0 ha1 => ⟨_, (hR0' τ ha0 ha1).1⟩)
    obtain ⟨A20, R20, hu20, hA20, hR20⟩ := hstep hs20' h20 ⟨_, sym hA0'⟩
      (fun {_} τ {_ _} ha0 ha1 => ⟨_, sym (hR0' τ ha0 ha1).1⟩)
    refine .quot (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (fun {_} ψ {a01 a02 a11 a12} ha0 ha1 =>
        trans (trans (hR10 ψ (hAv.refl_left ha0) (hAv.refl_left ha1)) (hR0' ψ ha0 ha1).1)
          (sym (hR20 ψ (hAv.refl_right ha0) (hAv.refl_right ha1))))
      fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', R1', R2', ht1, ht2, hA1', _, hA2', _, hR1', hR2'⟩ := hBr' ψ
    obtain ⟨A1, R1, hu1, hA1, hR1⟩ := hstep ht1 h1 ⟨_, hA1'⟩
      (fun {_} τ {_ _} ha0 ha1 => ⟨_, (hR1' τ ha0 ha1).1⟩)
    obtain ⟨A2, R2, hu2, hA2, hR2⟩ := hstep ht2 h2 ⟨_, hA2'⟩
      (fun {_} τ {_ _} ha0 ha1 => ⟨_, (hR2' τ ha0 ha1).1⟩)
    refine .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (fun {_} τ {a0 a1} ha0 ha1 => ?_) (fun {_} τ {a0 a1} ha0 ha1 => ?_)
    · have ha0' : RA.rel (DSub.comp τ ψ) a0 a0 := (CubPer.res_rel ..).mp ha0
      have ha1' : RA.rel (DSub.comp τ ψ) a1 a1 := (CubPer.res_rel ..).mp ha1
      have h0 := hR10 (DSub.comp τ ψ) ha0' ha1'
      simp only [← Ty.dsubst_comp, ← RelPer.res_at] at h0
      exact trans (trans (hR1 τ ha0 ha1) (hR1' τ ha0 ha1).1) (sym h0)
    · have ha0' : RA.rel (DSub.comp τ ψ) a0 a0 := (CubPer.res_rel ..).mp ha0
      have ha1' : RA.rel (DSub.comp τ ψ) a1 a1 := (CubPer.res_rel ..).mp ha1
      have h0 := hR20 (DSub.comp τ ψ) ha0' ha1'
      simp only [← Ty.dsubst_comp, ← RelPer.res_at] at h0
      exact trans (trans (hR2 τ ha0 ha1) (hR2' τ ha0 ha1).1) (sym h0)
  · -- pushout
    intro d T1' T2' A10' A20' B10' B20' C10' C20' f g f10' g10' f20' g20' RA RB RC
      hs10' hs20' hA0' _ hB0' _ hC0' _ hf10' hf20' hg10' hg20' hBr' T1 T2 hexp
    have hAv : PerValid S RA := (semTyStep_core hBP hA0').1
    have hBv : PerValid S RB := (semTyStep_core hBP hB0').1
    have hCv : PerValid S RC := (semTyStep_core hBP hC0').1
    have hCA : PerValid S (ArrowPer RC RA) := perValid_arrow hCv hAv
    have hCB : PerValid S (ArrowPer RC RB) := perValid_arrow hCv hBv
    have hstep : ∀ {k : Nat} {U V A' B' C' : Ty k 0} {f' g' : Tm k 0}
        {RA' RB' RC' RU : CubPer k},
        TySteps S V (.pushout A' B' C' f' g') →
        SemTyStep S Below U V RU →
        (∃ X, SemTyStep S Below A' X RA') →
        (∃ X, SemTyStep S Below B' X RB') →
        (∃ X, SemTyStep S Below C' X RC') →
        ∃ A B C f0 g0, TySteps S U (.pushout A B C f0 g0) ∧
          SemTyStep S Below A A' RA' ∧ SemTyStep S Below B B' RB' ∧ SemTyStep S Below C C' RC' ∧
          (ArrowPer RC' RA').rel DSub.id f0 f' ∧ (ArrowPer RC' RB').rel DSub.id g0 g' := by
      intro k U V A' B' C' f' g' RA' RB' RC' RU hv huv ⟨XA, hAX⟩ ⟨XB, hBX⟩ ⟨XC, hCX⟩
      cases huv with
      | @pushout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA1 RB1 RC1 hu hv' hA hB hC hf1 hf2 hg1 hg2 _ =>
        cases tySteps_det_nf hv hv' not_tyStep_pushout not_tyStep_pushout
        have eqA : RA1 = RA' := (semTyStep_core hBP hA).2.2.2.1 hAX
        have eqB : RB1 = RB' := (semTyStep_core hBP hB).2.2.2.1 hBX
        have eqC : RC1 = RC' := (semTyStep_core hBP hC).2.2.2.1 hCX
        subst eqA; subst eqB; subst eqC
        have hCA' := perValid_arrow (semTyStep_core hBP hC).1 (semTyStep_core hBP hA).1
        have hCB' := perValid_arrow (semTyStep_core hBP hC).1 (semTyStep_core hBP hB).1
        exact ⟨_, _, _, _, _, hu, hA, hB, hC,
          hCA'.trans hf1 (hCA'.sym hf2), hCB'.trans hg1 (hCB'.sym hg2)⟩
      | _ => sem_contra_r hv not_tyStep_pushout
    obtain ⟨U10, U20, _, _, hs1u0, hs2u0, h10, h20⟩ := hexp DSub.id
    rw [Ty.dsubst_id] at hs1u0 hs2u0 h10 h20
    obtain ⟨A10, B10, C10, f10, g10, hu10, hA10, hB10, hC10, hf10, hg10⟩ :=
      hstep hs10' h10 ⟨_, hA0'⟩ ⟨_, hB0'⟩ ⟨_, hC0'⟩
    obtain ⟨A20, B20, C20, f20, g20, hu20, hA20, hB20, hC20, hf20, hg20⟩ :=
      hstep hs20' h20 ⟨_, sym hA0'⟩ ⟨_, sym hB0'⟩ ⟨_, sym hC0'⟩
    refine .pushout (hs1u0.trans hu10) (hs2u0.trans hu20)
      (trans (trans hA10 hA0') (sym hA20))
      (trans (trans hB10 hB0') (sym hB20))
      (trans (trans hC10 hC0') (sym hC20))
      (hCA.trans hf10 hf10') (hCA.trans hf20 hf20')
      (hCB.trans hg10 hg10') (hCB.trans hg20 hg20') fun ψ => ?_
    obtain ⟨U1, U2, _, _, hs1, hs2, h1, h2⟩ := hexp ψ
    obtain ⟨A1', A2', B1', B2', C1', C2', f1', g1', f2', g2', ht1, ht2,
      hA1', _, hA2', _, hB1', _, hB2', _, hC1', _, hC2', _, hf1', hf2', hg1', hg2'⟩ := hBr' ψ
    obtain ⟨A1, B1, C1, f1p, g1p, hu1, hA1, hB1, hC1, hf1p, hg1p⟩ :=
      hstep ht1 h1 ⟨_, hA1'⟩ ⟨_, hB1'⟩ ⟨_, hC1'⟩
    obtain ⟨A2, B2, C2, f2p, g2p, hu2, hA2, hB2, hC2, hf2p, hg2p⟩ :=
      hstep ht2 h2 ⟨_, hA2'⟩ ⟨_, hB2'⟩ ⟨_, hC2'⟩
    have hCAψ := perValid_arrow (hCv.res_valid ψ) (hAv.res_valid ψ)
    have hCBψ := perValid_arrow (hCv.res_valid ψ) (hBv.res_valid ψ)
    exact .mk (hs1.trans hu1) (hs2.trans hu2)
      (trans (trans hA1 hA1') (sym (dsubst ψ hA10)))
      (trans (trans hA2 hA2') (sym (dsubst ψ hA20)))
      (trans (trans hB1 hB1') (sym (dsubst ψ hB10)))
      (trans (trans hB2 hB2') (sym (dsubst ψ hB20)))
      (trans (trans hC1 hC1') (sym (dsubst ψ hC10)))
      (trans (trans hC2 hC2') (sym (dsubst ψ hC20)))
      (hCAψ.trans hf1p hf1') (hCAψ.trans hf2p hf2')
      (hCBψ.trans hg1p hg1') (hCBψ.trans hg2p hg2')

theorem semTyBelow_props (S : Sig) (l : Nat) : BelowProps S (SemTyBelow S l) := by
  induction l with
  | zero =>
    exact {
      valid := fun hj => absurd hj (Nat.not_lt_zero _)
      unique_left := fun hj => absurd hj (Nat.not_lt_zero _)
      unique_right := fun hj => absurd hj (Nat.not_lt_zero _)
      unique_mid := fun hj => absurd hj (Nat.not_lt_zero _)
      sym := fun hj => absurd hj (Nat.not_lt_zero _)
      trans := fun hj => absurd hj (Nat.not_lt_zero _)
      dsubst := fun hj => absurd hj (Nat.not_lt_zero _)
      coh_exp := fun hj => absurd hj (Nat.not_lt_zero _)
    }
  | succ l ih =>
    refine {
      valid := fun {j} hj {d T1 T2 R} h => ?_
      unique_left := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      unique_right := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      unique_mid := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      sym := fun {j} hj {d T1 T2 R} h => ?_
      trans := fun {j} hj {d T1 T2 T3 R1 R2} h1 h2 => ?_
      dsubst := fun {j} hj {k d} σ {T1 T2 R} h => ?_
      coh_exp := fun {j} hj {d T1 T2 T1' T2' R'} h' hexp => ?_
    }
    · simp only [SemTyBelow] at h; split at h
      · exact ih.valid _ h
      · exact (semTyStep_core ih h).1
    · simp only [SemTyBelow] at h1 h2; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2; exact ih.unique_left hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2; exact (semTyStep_core ih h1).2.1 h2
    · simp only [SemTyBelow] at h1 h2; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2; exact ih.unique_right hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2; exact (semTyStep_core ih h1).2.2.1 h2
    · simp only [SemTyBelow] at h1 h2; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2; exact ih.unique_mid hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2; exact (semTyStep_core ih h1).2.2.2.1 h2
    · simp only [SemTyBelow] at h ⊢; split at h
      · rename_i hlt; simp only [hlt, ↓reduceDIte]; exact ih.sym hlt h
      · rename_i hge; simp only [hge, ↓reduceDIte]; exact (semTyStep_core ih h).2.2.2.2.1
    · simp only [SemTyBelow] at h1 h2 ⊢; split at h1
      · rename_i hlt; simp only [hlt, ↓reduceDIte] at h2 ⊢; exact ih.trans hlt h1 h2
      · rename_i hge; simp only [hge, ↓reduceDIte] at h2 ⊢; exact (semTyStep_core ih h1).2.2.2.2.2 h2
    · simp only [SemTyBelow] at h ⊢; split at h
      · rename_i hlt; simp only [hlt, ↓reduceDIte]; exact ih.dsubst hlt σ h
      · rename_i hge; simp only [hge, ↓reduceDIte]; exact semTyStep_dsubst ih σ h
    · simp only [SemTyBelow] at h' hexp ⊢
      by_cases hlt : j < l
      · simp only [hlt, ↓reduceDIte] at h' hexp ⊢; exact ih.coh_exp hlt h' hexp
      · simp only [hlt, ↓reduceDIte] at h' hexp ⊢; exact semTyStep_coh_exp ih h' hexp


end Feijoa.Model
