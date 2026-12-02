import Feijoa.Rules.CofDec

/-!
# Kernel Re-Export of Verified Cartesian Cofibration Decider (`Feijoa.Kernel.Cof`)

Re-exports the shared `Rules`-layer Cartesian cofibration decision procedure
(`Feijoa.Rules.CofDec`) under `Feijoa.Kernel`, preserving downstream `Kernel`
and `Audit` names while allowing `Feijoa.Extract` to consume `Feijoa.Rules.CofDec`
directly without importing `Feijoa.Kernel`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

export Feijoa.Rules (
  CofSat cofSat_dsubst cofSat_mono CofModels cofEntails_models
  DimEqn eqc conj dnf eshift isRefl0 mentions0 keep0 edown0 down0 cofNf
  conj_intro conj_proj in_dnf dnf_elim dnf_sub dshift_conj dshift_dnf cofNf_equiv
  SatConj cofSat_nf dassign assign cofSolve choices branchOk entailsDec cofEqDec
  EntailsUnifier entailsUnifier_dim entailsUnifier_assign
  cofSolve_entails branchOk_entails entails_split choices_pick models_entailsDec
)

theorem entailsDec_sound {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (h : entailsDec d Φ a = true) : CofEntails Φ a :=
  Feijoa.Rules.entailsDec_sound Φ a h

theorem entailsDec_complete {d : Nat} (Φ : FaceCtx d) (a : Cof d)
    (h : CofEntails Φ a) : entailsDec d Φ a = true :=
  Feijoa.Rules.entailsDec_complete Φ a h

theorem models_iff_entails {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    CofModels Φ a ↔ CofEntails Φ a :=
  Feijoa.Rules.models_iff_entails Φ a

theorem cofEqDec_sound {d : Nat} (Φ : FaceCtx d) (a b : Cof d)
    (h : cofEqDec d Φ a b = true) : CofEq Φ a b :=
  Feijoa.Rules.cofEqDec_sound Φ a b h

theorem cofEqDec_complete {d : Nat} (Φ : FaceCtx d) (a b : Cof d)
    (h : CofEq Φ a b) : cofEqDec d Φ a b = true :=
  Feijoa.Rules.cofEqDec_complete Φ a b h

end Feijoa.Kernel
