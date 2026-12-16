import Feijoa.Kernel.Cof.Defs
import Feijoa.Rules.CofDec

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

export Feijoa.Rules (
  CofSat cofSat_dsubst cofSat_mono CofModels cofEntails_models
  conj_intro conj_proj in_dnf dnf_elim dnf_sub dshift_conj dshift_dnf cofNf_equiv
  SatConj cofSat_nf
  EntailsUnifier entailsUnifier_dim entailsUnifier_assign
  cofSolve_entails branchOk_entails entails_split choices_pick
  consistentChoicesFrom_eq consistentChoices_eq
  entailsSpec_sound models_entailsSpec cofSolveFast_map_toDSub models_entailsDec
)

theorem entailsFast_eq {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    entailsFast d Φ a = entailsSpec d Φ a :=
  Feijoa.Rules.entailsFast_eq Φ a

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
