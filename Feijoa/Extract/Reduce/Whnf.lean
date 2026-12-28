import Feijoa.Extract.Reduce.Sound
import Feijoa.Extract.Reduce.Fills.Reducts
import Feijoa.Extract.Reduce.Fills.Sound

/-!
# The reducer follows the reduction relation (`extWhnfTy_red`, `extWhnfTm_red`, `extNormTy_red`)

The reducer drops the tube of a composition on a face that cannot hold (`extLiveTube`). The relation
`TyRed`/`TmRed` keeps every tube. So the theorems here follow two terms: the one that the reducer
works on, and the same term with its tubes still in place, which takes the `TmRed` steps. `TmFills`
relates the two.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-- `A` reduces to a type that is `A'` with its dropped tubes filled in. -/
def TyRedFills (S : Sig) {d n : Nat} (A A' : Ty d n) : Prop := ∃ B, TyRed S A B ∧ TyFills False B A'

/-- `t` reduces to a term that is `t'` with its dropped tubes filled in. -/
def TmRedFills (S : Sig) {d n : Nat} (t t' : Tm d n) : Prop := ∃ u, TmRed S t u ∧ TmFills False u t'

theorem TyRedFills.here {S : Sig} {d n : Nat} {A A' : Ty d n} (h : TyFills False A A') :
    TyRedFills S A A' := ⟨_, .refl, h⟩

theorem TmRedFills.here {S : Sig} {d n : Nat} {t t' : Tm d n} (h : TmFills False t t') :
    TmRedFills S t t' := ⟨_, .refl, h⟩

theorem TyRedFills.step {S : Sig} {d n : Nat} {A B A' : Ty d n} (hr : TyRed S A B)
    (h : TyRedFills S B A') : TyRedFills S A A' := by
  obtain ⟨C, hr', hf⟩ := h; exact ⟨C, hr.trans hr', hf⟩

theorem TmRedFills.step {S : Sig} {d n : Nat} {t u t' : Tm d n} (hr : TmRed S t u)
    (h : TmRedFills S u t') : TmRedFills S t t' := by
  obtain ⟨v, hr', hf⟩ := h; exact ⟨v, hr.trans hr', hf⟩

/-! ## Faces that hold, and the tube of the `Glue` rule -/

private theorem not_dead_of_sat {d : Nat} {φ : Cof d} (h : extCofSatBool DSub.id φ = true) :
    ¬ DeadFace φ := fun hdead => by
  have hbot : CofEntails (d := d) [] .cbot := hdead.cut_all (by
    intro ψ hψ; cases List.mem_singleton.mp hψ; exact extCofSatBool_id_sound h)
  exact absurd (extCofSatBool_id_complete hbot) (by simp [extCofSatBool])

theorem TmFills.of_sat {d m n : Nat} {φ : Cof d} {t t' : Tm m n}
    (h : TmFills (False ∨ DeadFace φ) t t') (hφ : extCofSatBool DSub.id φ = true) :
    TmFills False t t' := h.mono fun h => h.elim id (not_dead_of_sat hφ)

theorem TmFills.extLiveTube {D : Prop} {d n : Nat} {φ : Cof d} {u u' : Tm (d + 1) n}
    (h : TmFills (D ∨ DeadFace φ) u u') :
    TmFills (D ∨ DeadFace φ) u (Extract.extLiveTube φ u') := by
  unfold Extract.extLiveTube
  split
  · next hdead => exact .dropped (.inr (entailsDec_sound _ _ hdead))
  · exact h

/-! ## Application spines -/

/-- `TmFills` for each pair of arguments of two lists. -/
inductive ArgFills (D : Prop) {d n : Nat} : List (Tm d n) → List (Tm d n) → Prop where
  | nil : ArgFills D [] []
  | cons {t t' : Tm d n} {ts ts' : List (Tm d n)} :
      TmFills D t t' → ArgFills D ts ts' → ArgFills D (t :: ts) (t' :: ts')

theorem TmFills.mkApps {D : Prop} {d n : Nat} {h h' : Tm d n} {args args' : List (Tm d n)}
    (hh : TmFills D h h') (hargs : ArgFills D args args') :
    TmFills D (mkApps h args) (mkApps h' args') := by
  induction hargs generalizing h h' with
  | nil => exact hh
  | cons ht _ ih => exact ih (.binOp hh ht)

theorem TmFills.peelApps {d n : Nat} {t t' : Tm d n} {args args' : List (Tm d n)}
    (h : TmFills False t t') (hargs : ArgFills False args args') :
    TmFills False (peelApps t args).1 (peelApps t' args').1 ∧
      ArgFills False (peelApps t args).2 (peelApps t' args').2 := by
  revert t args
  fun_induction Syntax.peelApps t' args' with
  | case1 _ _ _ _ _ ih => intro t args h hargs; cases h with | binOp hf hu =>
      have := ih hf (.cons hu hargs)
      exact this
  | case2 _ _ _ _ hne =>
      intro t args h hargs
      have h' := h
      cases h with
      | dropped hd => exact hd.elim
      | @binOp _ _ _ op =>
          cases op with
          | app => exact (hne _ _ rfl).elim
          | _ => exact ⟨h', hargs⟩
      | _ => exact ⟨h', hargs⟩

private theorem option_bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem tmRed_mkApps_step {S : Sig} {d n : Nat} {h1 h2 : Tm d n}
    (hr : TmRed S h1 h2) : ∀ (args : List (Tm d n)), TmRed S (mkApps h1 args) (mkApps h2 args)
  | [] => hr
  | _ :: us => tmRed_mkApps_step (TmRed.app_step hr) us

private theorem mkApps_peelApps_red {S : Sig} {d n : Nat} {f u h : Tm d n}
    (hr : TmRed S (peelApps f [u]).1 h) :
    TmRed S (.app f u) (mkApps h (peelApps f [u]).2) := by
  have := tmRed_mkApps_step hr (peelApps f [u]).2
  rwa [mkApps_peelApps f [u]] at this

private theorem tsubst_lift_single {d n k : Nat} (γ : TSub d n (n + k)) (b : Tm d (n + k + 1))
    (u : Tm d n) :
    (b.tsubst (TSub.lift γ)).tsubst1 u = b.tsubst (TSub.comp (TSub.single u) (TSub.lift γ)) := by
  simp only [Tm.tsubst1, Tm.tsubst_comp]

private theorem spine_empty_fills {d n : Nat} :
    SubFills (d := d) False TSub.id (TSub.spine (m := n) (k := 0) #[] rfl) := by
  rw [TSub.spine_empty]; exact .refl _

/-- `betaSpineStep` on `body'` and `args'`, followed by `TmRed` on the terms with their tubes. The
    substitution `γ` holds the arguments used up so far. -/
private theorem betaSpineStep_red {S : Sig} {d n : Nat} :
    ∀ {k : Nat} (body' : Tm d (n + k)) (acc : Array (Tm d n)) (hlen : acc.size = k)
      {body : Tm d (n + k)} {γ : TSub d n (n + k)} {args args' : List (Tm d n)}
      {red : Tm d n} {rem : List (Tm d n)},
      TmFills False body body' → SubFills False γ (TSub.spine acc hlen) →
      ArgFills False args args' → betaSpineStep body' acc hlen args' = some (red, rem) →
      TmRedFills S (mkApps (body.tsubst γ) args) (mkApps red rem)
  | k, _, _, _, _, _, _, _, _, _, hbody, hγ, .nil, hstep => by
      simp only [betaSpineStep] at hstep
      cases k with
      | zero => cases hstep
      | succ k =>
          simp only [Tm.tsubstFast_eq, FastTSub.toTSub] at hstep
          cases hstep
          exact .here (hbody.tsubst hγ)
  | k, _, acc, hlen, _, _, _, _, _, _, hbody, hγ, .cons (t' := u') (ts := us) hu hus, hstep => by
      simp only [betaSpineStep] at hstep
      split at hstep
      · next A b =>
          cases hbody with | lam _ hb =>
          refine .step (tmRed_mkApps_step (.pi_beta) us) ?_
          rw [tsubst_lift_single]
          refine betaSpineStep_red (k := k + 1) b (acc.push u') (by simp [hlen]) hb ?_ hus hstep
          rw [← TSub.spine_push acc hlen u']
          intro x
          exact (hγ.lift x).tsubst (.single hu)
      · cases k with
        | zero => cases hstep
        | succ k =>
            simp only [Tm.tsubstFast_eq, FastTSub.toTSub] at hstep
            cases hstep
            exact .here ((hbody.tsubst hγ).mkApps (.cons hu hus))

/-- Proves `TmFills` or `TyFills` from the hypotheses and the lemmas on the rules' reducts. -/
local macro "fills" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact .refl _
    | with_reducible first
      | apply TyFills.tsubst1 | apply TmFills.tsubst1 | apply TmFills.tsubst2
      | apply TmFills.tsubst3 | apply TmFills.dsubst | apply TyFills.dsubst
      | apply TmFills.coe
      | apply TmFills.comGlueReduct | apply TmFills.comUReduct
      | apply TmFills.comPiReduct | apply TmFills.comSigmaReduct
      | apply TmFills.s1RecFhcomReduct | apply TmFills.suspRecFhcomReduct
      | apply TmFills.comSuspReduct | apply TmFills.coeSuspFhcomReduct
      | apply TmFills.truncRecSquashReduct | apply TmFills.truncRecFhcomReduct
      | apply TmFills.comTruncReduct | apply TmFills.coeTruncFhcomReduct
      | apply TmFills.comIdReduct | apply TmFills.coeIdIdInReduct
      | apply TmFills.coeIdFhcomReduct | apply TmFills.idRecIdInReduct
      | apply TmFills.idRecFhcomReduct | apply TmFills.quotRecEqReduct
      | apply TmFills.quotRecTruncReduct | apply TmFills.quotRecFhcomReduct
      | apply TmFills.coeQuotEqReduct | apply TmFills.coeQuotTruncReduct
      | apply TmFills.comQuotReduct | apply TmFills.coeQuotFhcomReduct
      | apply TmFills.pushoutRecFhcomReduct | apply TmFills.coePushoutGlueReduct
      | apply TmFills.comPushoutReduct | apply TmFills.coePushoutFhcomReduct
      | constructor)

/-- Turns the reducer's flat comparisons back into the propositions they decide (`extCofSatIdBool_eq`,
    `Dim.beq_eq_decide`, `{Cof,Ty,Tm}.beqFast_eq`) and its level instantiation into `Tm.lsubst`
    (`Tm.lsubstFast_eq`), so each case of `extWhnfTy_red`/`extWhnfTm_red` reads as the reduction
    rule it implements. -/
local macro "ext_flat_simp" " at " h:ident : tactic => `(tactic|
  simp only [extCofSatIdBool_eq, Dim.beq_eq_decide, decide_eq_true_eq, Cof.beqFast_eq,
    Ty.beqFast_eq, Tm.beqFast_eq, Tm.lsubstFast_eq] at $h:ident)

/-- The statement of `extWhnfTy_red` for one amount of fuel. -/
private abbrev WhnfTyRed (fuel : Nat) (S : Sig) : Prop :=
  ∀ {d n : Nat} {A0 A A' : Ty d n}, TyFills False A0 A → extWhnfTy fuel S A = some A' →
    TyRedFills S A0 A'

/-- The statement of `extWhnfTm_red` for one amount of fuel. -/
private abbrev WhnfTmRed (fuel : Nat) (S : Sig) : Prop :=
  ∀ {d n : Nat} {t0 t t' : Tm d n}, TmFills False t0 t → extWhnfTm fuel S t = some t' →
    TmRedFills S t0 t'

private theorem whnfTyRed_succ {fuel : Nat} {S : Sig} (ihTy : WhnfTyRed fuel S)
    (ihTm : WhnfTmRed fuel S) : WhnfTyRed (fuel + 1) S := by
  intro d n A0 A A' hf h
  match A with
  | .el a =>
      cases hf
      simp only [extWhnfTy] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨a', ha, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) ha
      refine .step (.el_cong hrg) ?_
      split at h1
      · cases h1; cases hfg; exact .step .el_cEmpty (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cUnit (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cBool (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cNat (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cU (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cSum (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cPi (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cSigma (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cPathP (.here (by fills))
      · cases hfg; exact .step .el_cGlue (ihTy (by fills) h1)
      · cases h1; cases hfg; exact .step .el_cList (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cS1 (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cSusp (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cTrunc (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cId (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cQuot (.here (by fills))
      · cases h1; cases hfg; exact .step .el_cPushout (.here (by fills))
      · cases hfg; exact .step .el_lift (ihTy (by fills) h1)
      · cases h1; exact .here (by fills)
  | .glue φ T e B =>
      cases hf
      simp only [extWhnfTy] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases hφ : extCofSatBool DSub.id φ with
      | true =>
          simp only [hφ, ↓reduceIte] at h
          exact .step (.glue_face hφ) (ihTy (by fills) h)
      | false =>
          simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .leaf _ | .unOp _ _ | .sum _ _
  | .binder _ _ _ | .pathP _ _ _ | .id _ _ _ | .quot _ _
  | .pushout _ _ _ _ _ =>
      cases hf
      cases h; exact .here (by fills)

set_option maxHeartbeats 1600000 in
private theorem whnfTmRed_succ {fuel : Nat} {S : Sig} (ihTy : WhnfTyRed fuel S)
    (ihTm : WhnfTmRed fuel S) : WhnfTmRed (fuel + 1) S := by
  intro d n t0 t t' hf h
  match t with
  | .const c ls =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases hc : S.lookup c with
      | none => rw [hc] at h; cases h; exact .here (by fills)
      | some decl =>
          rw [hc] at h
          cases decl with
          | mk A kind u =>
              cases kind with
              | defDecl body =>
                  dsimp only at h
                  split at h
                  · rename_i hlen
                    rw [Tm.closedShiftFast_eq] at h
                    exact .step (.const_def hc hlen) (ihTm (.refl _) h)
                  · cases h; exact .here (by fills)
              | opaqueDecl _ | axiomDecl => cases h; exact .here (by fills)
  | .ann e A =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      exact .step .ann_beta (ihTm (by fills) h)
  | .app f u =>
      cases hf with | binOp hff hfu =>
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨head', hhd, h1⟩ := option_bind_some h
      obtain ⟨hhead, hargs⟩ := TmFills.peelApps (args := [_]) (args' := [u])
        hff (.cons hfu .nil)
      obtain ⟨_, hrg, hfg⟩ := ihTm hhead hhd
      refine .step (mkApps_peelApps_red hrg) ?_
      cases hsp : betaSpineStep head' #[] rfl (peelApps f [u]).2 with
      | some p =>
          rcases p with ⟨reduced, rem⟩
          rw [hsp] at h1
          obtain ⟨_, hrb, hfb⟩ :=
            betaSpineStep_red (S := S) head' #[] rfl hfg spine_empty_fills hargs hsp
          rw [Tm.tsubst_id] at hrb
          exact .step hrb (ihTm hfb h1)
      | none =>
          rw [hsp] at h1; cases h1; exact .here (hfg.mkApps hargs)
  | .fst p =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨p', hp, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hp
      refine .step (.fst_step hrg) ?_
      split at h1
      · cases hfg; exact .step .sigma_fst (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .snd p =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨p', hp, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hp
      refine .step (.snd_step hrg) ?_
      split at h1
      · cases hfg; exact .step .sigma_snd (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .papp p r =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨p', hp, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hp
      refine .step (.papp_step hrg) ?_
      split at h1
      · simp only [Tm.dsubst1Fast_eq] at h1
        cases hfg; exact .step .papp_plam (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .boolRec C s u0 u1 =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨s', hs, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hs
      refine .step (.boolRec_step hrg) ?_
      split at h1
      · cases hfg; exact .step .boolRec_true (ihTm (by fills) h1)
      · cases hfg; exact .step .boolRec_false (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .natRec C z step s =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨s', hs, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hs
      refine .step (.natRec_step hrg) ?_
      split at h1
      · cases hfg; exact .step .natRec_zero (ihTm (by fills) h1)
      · simp only [Tm.tsubst2Fast_eq] at h1
        cases hfg; exact .step .natRec_succ (ihTm (by fills) h1)
      · cases hfg; exact .step .natRec_natLit_zero (ihTm (by fills) h1)
      · simp only [Tm.tsubst2Fast_eq] at h1
        cases hfg; exact .step .natRec_natLit_succ (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .sumRec C u v s =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨s', hs, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hs
      refine .step (.sumRec_step hrg) ?_
      split at h1
      · simp only [Tm.tsubst1Fast_eq] at h1
        cases hfg; exact .step .sumRec_inl (ihTm (by fills) h1)
      · simp only [Tm.tsubst1Fast_eq] at h1
        cases hfg; exact .step .sumRec_inr (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .listRec C z c xs =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨xs', hxs, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hxs
      refine .step (.listRec_step hrg) ?_
      split at h1
      · cases hfg; exact .step .listRec_nil (ihTm (by fills) h1)
      · simp only [Tm.tsubst3Fast_eq] at h1
        cases hfg; exact .step .listRec_cons (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .loop r =>
      cases hf
      cases r with
      | zero =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .step .loop_zero (.here (by fills))
      | one =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .step .loop_one (.here (by fills))
      | var _ =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .s1Rec C b l x =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨x', hx, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hx
      refine .step (.s1Rec_step hrg) ?_
      split at h1
      · cases hfg; exact .step .s1Rec_base (ihTm (by fills) h1)
      · simp only [Tm.dsubst1Fast_eq] at h1
        cases hfg; exact .step .s1Rec_loop (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg with | fhcom hfA => cases hfA; exact .step .s1Rec_fhcom (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .merid a r =>
      cases hf
      cases r with
      | zero =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .step .merid_zero (.here (by fills))
      | one =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .step .merid_one (.here (by fills))
      | var _ =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .suspRec C nTerm sTerm m x =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨x', hx, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hx
      refine .step (.suspRec_step hrg) ?_
      split at h1
      · cases hfg; exact .step .suspRec_north (ihTm (by fills) h1)
      · cases hfg; exact .step .suspRec_south (ihTm (by fills) h1)
      · simp only [Tm.tsubst1Fast_eq, Tm.dsubst1Fast_eq] at h1
        cases hfg; exact .step .suspRec_merid (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg with | fhcom hfA => cases hfA; exact .step .suspRec_fhcom (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .coeSusp A r r' b =>
      cases hf with | coeHit hA _ =>
      cases hA
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .coeSusp_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        obtain ⟨b', hb, h1⟩ := option_bind_some h
        obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hb
        refine .step (.coeSusp_step hrg) ?_
        split at h1
        · cases h1; cases hfg; exact .step .coeSusp_north (.here (by fills))
        · cases h1; cases hfg; exact .step .coeSusp_south (.here (by fills))
        · cases hfg; exact .step .coeSusp_merid (ihTm (by fills) h1)
        · try unfold_reducts at h1
          cases hfg with | fhcom hfA => cases hfA; exact .step .coeSusp_fhcom (ihTm (by fills) h1)
        · cases h1; exact .here (by fills)
  | .squash x y r =>
      cases hf
      cases r with
      | zero =>
          simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
          exact .step .squash_zero (ihTm (by fills) h)
      | one =>
          simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
          exact .step .squash_one (ihTm (by fills) h)
      | var _ =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .truncRec C f sq x =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨x', hx, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hx
      refine .step (.truncRec_step hrg) ?_
      split at h1
      · simp only [Tm.tsubst1Fast_eq] at h1
        cases hfg; exact .step .truncRec_inTrunc (ihTm (by fills) h1)
      · cases hfg; exact .step .truncRec_squash (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg with | fhcom hfA => cases hfA; exact .step .truncRec_fhcom (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .coeTrunc A r r' b =>
      cases hf with | coeHit hA _ =>
      cases hA
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .coeTrunc_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        obtain ⟨b', hb, h1⟩ := option_bind_some h
        obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hb
        refine .step (.coeTrunc_step hrg) ?_
        split at h1
        · cases h1; cases hfg; exact .step .coeTrunc_inTrunc (.here (by fills))
        · cases hfg; exact .step .coeTrunc_squash (ihTm (by fills) h1)
        · try unfold_reducts at h1
          cases hfg with | fhcom hfA => cases hfA; exact .step .coeTrunc_fhcom (ihTm (by fills) h1)
        · cases h1; exact .here (by fills)
  | .idRec A a0 C dTerm e =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨e', he, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) he
      refine .step (.idRec_step hrg) ?_
      split at h1
      · try unfold_reducts at h1
        cases hfg; exact .step .idRec_idIn (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg with | fhcom hfA => cases hfA; exact .step .idRec_fhcom (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .coeId A a0 a1 r r' b =>
      cases hf with | coeHit hA _ =>
      cases hA
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .coeId_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        obtain ⟨b', hb, h1⟩ := option_bind_some h
        obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hb
        refine .step (.coeId_step hrg) ?_
        split at h1
        · try unfold_reducts at h1
          cases hfg; exact .step .coeId_idIn (ihTm (by fills) h1)
        · try unfold_reducts at h1
          cases hfg with | fhcom hfA => cases hfA; exact .step .coeId_fhcom (ihTm (by fills) h1)
        · cases h1; exact .here (by fills)
  | .quotEq a0 a1 rel r =>
      cases hf
      cases r with
      | zero =>
          simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
          exact .step .quotEq_zero (ihTm (by fills) h)
      | one =>
          simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
          exact .step .quotEq_one (ihTm (by fills) h)
      | var _ =>
          simp only [extWhnfTm, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .quotTrunc x y p q r s =>
      cases hf
      cases r with
      | zero =>
          simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
          exact .step .quotTrunc_r0 (ihTm (by fills) h)
      | one =>
          simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
          exact .step .quotTrunc_r1 (ihTm (by fills) h)
      | var _ =>
          cases s with
          | zero =>
              simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
              exact .step .quotTrunc_s0 (ihTm (by fills) h)
          | one =>
              simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
              exact .step .quotTrunc_s1 (ihTm (by fills) h)
          | var _ =>
              simp only [extWhnfTm, Option.some.injEq] at h
              subst h; exact .here (by fills)
  | .quotRec C f eq tr x =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨x', hx, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hx
      refine .step (.quotRec_step hrg) ?_
      split at h1
      · simp only [Tm.tsubst1Fast_eq] at h1
        cases hfg; exact .step .quotRec_quotIn (ihTm (by fills) h1)
      · cases hfg; exact .step .quotRec_quotEq (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg; exact .step .quotRec_quotTrunc (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg with | fhcom hfA => cases hfA; exact .step .quotRec_fhcom (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .coeQuot A R r r' b =>
      cases hf with | coeHit hA _ =>
      cases hA
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .coeQuot_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        obtain ⟨b', hb, h1⟩ := option_bind_some h
        obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hb
        refine .step (.coeQuot_step hrg) ?_
        split at h1
        · cases h1; cases hfg; exact .step .coeQuot_quotIn (.here (by fills))
        · try unfold_reducts at h1
          cases hfg; exact .step .coeQuot_quotEq (ihTm (by fills) h1)
        · try unfold_reducts at h1
          cases hfg; exact .step .coeQuot_quotTrunc (ihTm (by fills) h1)
        · try unfold_reducts at h1
          cases hfg with | fhcom hfA => cases hfA; exact .step .coeQuot_fhcom (ihTm (by fills) h1)
        · cases h1; exact .here (by fills)
  | .glueP f g c r =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases r with
      | zero => exact .step .glueP_zero (ihTm (by fills) h)
      | one => exact .step .glueP_one (ihTm (by fills) h)
      | var i => cases h; exact .here (by fills)
  | .pushoutRec M fl fr fg x =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨x', hx, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hx
      refine .step (.pushoutRec_step hrg) ?_
      split at h1
      · simp only [Tm.tsubst1Fast_eq] at h1
        cases hfg; exact .step .pushoutRec_inlP (ihTm (by fills) h1)
      · simp only [Tm.tsubst1Fast_eq] at h1
        cases hfg; exact .step .pushoutRec_inrP (ihTm (by fills) h1)
      · simp only [Tm.tsubst1Fast_eq, Tm.dsubst1Fast_eq] at h1
        cases hfg; exact .step .pushoutRec_glueP (ihTm (by fills) h1)
      · try unfold_reducts at h1
        cases hfg with | fhcom hfA => cases hfA; exact .step .pushoutRec_fhcom (ihTm (by fills) h1)
      · cases h1; exact .here (by fills)
  | .coePushout A B C f g r r' b =>
      cases hf with | coeHit hA _ =>
      cases hA
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .coePushout_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        obtain ⟨b', hb, h1⟩ := option_bind_some h
        obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hb
        refine .step (.coePushout_step hrg) ?_
        split at h1
        · cases h1; cases hfg; exact .step .coePushout_inlP (.here (by fills))
        · cases h1; cases hfg; exact .step .coePushout_inrP (.here (by fills))
        · try unfold_reducts at h1
          cases hfg; exact .step .coePushout_glueP (ihTm (by fills) h1)
        · try unfold_reducts at h1
          cases hfg with | fhcom hfA => cases hfA; exact .step .coePushout_fhcom (ihTm (by fills) h1)
        · cases h1; exact .here (by fills)
  | .coeHit (.leaf _) _ _ _ | .coeHit (.unOp .list _) _ _ _
  | .coeHit (.sum _ _) _ _ _ | .coeHit (.binder _ _ _) _ _ _
  | .coeHit (.pathP _ _ _) _ _ _ | .coeHit (.el _) _ _ _
  | .coeHit (.glue _ _ _ _) _ _ _ =>
      cases hf
      cases h; exact .here (by fills)
  | .split φ u1 ψ u2 =>
      cases hf with
      | dropped hd => exact hd.elim
      | split hu1 hu2 =>
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases hφ : extCofSatBool DSub.id φ with
      | true =>
          simp only [hφ, ↓reduceIte] at h
          exact .step (.split_l hφ) (ihTm (hu1.of_sat hφ) h)
      | false =>
          simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
          cases hψ : extCofSatBool DSub.id ψ with
          | true =>
              simp only [hψ, ↓reduceIte] at h
              exact .step (.split_r hψ) (ihTm (hu2.of_sat hψ) h)
          | false =>
              simp only [hψ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h; exact .here (by fills)
  | .lift a =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      obtain ⟨a', ha, h1⟩ := option_bind_some h
      obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) ha
      refine .step (.lift_step hrg) ?_
      split at h1
      · cases h1; cases hfg; exact .step .lift_cEmpty (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cUnit (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cBool (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cNat (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cU (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cSum (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cPi (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cSigma (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cPathP (.here (by fills))
      · cases hfg; exact .step .lift_cGlue (ihTm (by fills) h1)
      · cases h1; cases hfg; exact .step .lift_cList (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cS1 (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cSusp (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cTrunc (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cId (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cQuot (.here (by fills))
      · cases h1; cases hfg; exact .step .lift_cPushout (.here (by fills))
      · cases h1; exact .here (by fills)
  | .cGlue φ u e b =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases hφ : extCofSatBool DSub.id φ with
      | true =>
          simp only [hφ, ↓reduceIte] at h
          exact .step (.cGlue_face hφ) (ihTm (by fills) h)
      | false =>
          simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .glueTm φ T e B u a =>
      cases hf
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases hφ : extCofSatBool DSub.id φ with
      | true =>
          simp only [hφ, ↓reduceIte] at h
          exact .step (.glueTm_face hφ) (ihTm (by fills) h)
      | false =>
          simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact .here (by fills)
  | .unglue φ e B g =>
      cases hf with | unglue hfe hfB _ =>
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      cases hφ : extCofSatBool DSub.id φ with
      | true =>
          simp only [hφ, ↓reduceIte] at h
          exact .step (.unglue_face hφ) (ihTm (by fills) h)
      | false =>
          simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨g', hg, h1⟩ := option_bind_some h
          obtain ⟨_, hrg, hfg⟩ := ihTm (by assumption) hg
          refine .step (.unglue_step hrg) ?_
          split at h1
          · rename_i φ' T' e' B' u' a'
            by_cases hmatch : (φ' = φ && e' = e && B' = B && e.whole && B.whole) = true
            · simp only [hmatch, ↓reduceIte] at h1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
              obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, he⟩, hB⟩ := hmatch
              -- The source has the same `e` and `B` at both places, since neither has a dropped tube.
              cases hfg with | glueTm _ hfe' hfB' _ _ =>
              obtain rfl := hfe.eq_of_whole he
              obtain rfl := hfB.eq_of_whole hB
              obtain rfl := hfe'.eq_of_whole he
              obtain rfl := hfB'.eq_of_whole hB
              exact .step .unglue_beta (ihTm (by fills) h1)
            · rw [ite_eq_right hmatch, Option.some.injEq] at h1
              subst h1; exact .here (by fills)
          · cases h1; exact .here (by fills)
  | .com A r r' φ u b =>
      cases hf with | com _ ht hfb =>
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .com_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte, Tm.dsubst1Fast_eq] at h
            exact .step (.com_face hφ) (ihTm ((ht.of_sat hφ).dsubst _) h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨A', hA, h1⟩ := option_bind_some h
            obtain ⟨_, hrg, hfg⟩ := ihTy (by assumption) hA
            refine .step (.com_ty_step hrg) ?_
            split at h1
            · cases hfg; exact .step .com_u (ihTm (by fills) h1)
            · cases hfg with | glue hfT hfe hfB =>
              exact .step .com_glue
                (ihTm (.comGlueReduct hfT hfe hfB ht.extLiveTube hfb) h1)
            · cases hfg; exact .step .com_pi (ihTm (by fills) h1)
            · cases hfg; exact .step .com_sigma (ihTm (by fills) h1)
            · cases hfg; exact .step .com_s1 (ihTm (by fills) h1)
            · cases hfg; exact .step .com_susp (ihTm (by fills) h1)
            · cases hfg; exact .step .com_trunc (ihTm (by fills) h1)
            · cases hfg; exact .step .com_id (ihTm (by fills) h1)
            · cases hfg; exact .step .com_quot (ihTm (by fills) h1)
            · cases hfg; exact .step .com_pushout (ihTm (by fills) h1)
            · cases h1; exact .here (by fills)
  | .fhcom A r r' φ u b =>
      cases hf with | fhcom _ ht _ =>
      simp only [extWhnfTm] at h; try ext_flat_simp at h; try unfold_reducts at h
      by_cases hrr : r = r'
      · subst hrr
        simp only [↓reduceIte] at h
        exact .step .fhcom_refl (ihTm (by fills) h)
      · simp only [hrr, ↓reduceIte] at h
        cases hφ : extCofSatBool DSub.id φ with
        | true =>
            simp only [hφ, ↓reduceIte, Tm.dsubst1Fast_eq] at h
            exact .step (.fhcom_face hφ) (ihTm ((ht.of_sat hφ).dsubst _) h)
        | false =>
            simp only [hφ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; exact .here (by fills)
  | .leaf k => cases k <;> (cases h; exact .here (by fills))
  | .cBinder op _ _ => cases op <;> (cases h; exact .here (by fills))
  | .var _ | .emptyRec _ _
  | .succ _ | .inl _ | .inr _ | .lam _ _ | .pair _ _
  | .plam _ | .cSum _ _ | .cPathP _ _ _
  | .cons _ _ | .cList _ | .cSusp _ | .inTrunc _ | .cTrunc _
  | .idIn _ _ | .cId _ _ _ | .quotIn _ | .cQuot _ _
  | .inlP _ | .inrP _ | .cPushout _ _ _ _ _ =>
      cases hf
      cases h; exact .here (by fills)

private theorem whnfRed (S : Sig) : ∀ fuel : Nat, WhnfTyRed fuel S ∧ WhnfTmRed fuel S
  | 0 => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | fuel + 1 =>
      have ih := whnfRed S fuel
      ⟨whnfTyRed_succ ih.1 ih.2, whnfTmRed_succ ih.1 ih.2⟩

/-- If the reducer takes `A` to `A'` and `A0` is `A` with its dropped tubes filled in, then `A0`
    reduces by `TyRed` to `A'` with its dropped tubes filled in. -/
theorem extWhnfTy_red (fuel : Nat) (S : Sig) {d n : Nat} {A0 A A' : Ty d n}
    (hf : TyFills False A0 A) (h : extWhnfTy fuel S A = some A') : TyRedFills S A0 A' :=
  (whnfRed S fuel).1 hf h

/-- `extWhnfTy_red` for terms. -/
theorem extWhnfTm_red (fuel : Nat) (S : Sig) {d n : Nat} {t0 t t' : Tm d n}
    (hf : TmFills False t0 t) (h : extWhnfTm fuel S t = some t') : TmRedFills S t0 t' :=
  (whnfRed S fuel).2 hf h

/-- Recursive open type normalizer decoding `El` / `Glue` through `Sum`/`Π`/`Σ`/`List`
    while leaving erased `PathP` bodies untouched. -/
theorem extNormTy_id_of_f2 (fuel : Nat) (S : Sig) {d n : Nat} {A : Ty d n}
    (hf2 : A.isF2Skeleton = true) : extNormTy fuel S A = some A := by
  simp [extNormTy, hf2]

private theorem extNormTyAux_succ_eq (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) :
    extNormTyAux (fuel + 1) S A = extNormTy (fuel + 1) S A := by
  unfold extNormTy
  cases hf2 : A.isF2Skeleton with
  | true => simp [extNormTyAux, hf2]
  | false => rfl

/-- Unfolding of `extNormTy (fuel + 1)` when `extWhnfTy` reaches an atomic `F2` type. -/
theorem extNormTy_succ_atom (fuel : Nat) (S : Sig) {d n : Nat} {A B : Ty d n}
    (hf2 : A.isF2Skeleton = false)
    (hwh : extWhnfTy (fuel + 1) S A = some B)
    (hAtom : B = .empty ∨ B = .unit ∨ B = .bool ∨ B = .nat ∨
      (∃ P a0 a1, B = .pathP P a0 a1) ∨ (∃ T a0 a1, B = .id T a0 a1)) :
    extNormTy (fuel + 1) S A = some B := by
  simp only [extNormTy, hf2, Bool.false_eq_true, ↓reduceIte, extNormTyAux, hwh, Option.bind]
  rcases hAtom with rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

/-- Unfolding of `extNormTy (fuel + 2)` on a non-`F2`-skeleton type into `extWhnfTy`
    followed by recursive `extNormTy (fuel + 1)` on compound type formers. -/
theorem extNormTy_succ_of_false (fuel : Nat) (S : Sig) {d n : Nat} {A : Ty d n}
    (hf2 : A.isF2Skeleton = false) :
    extNormTy (fuel + 2) S A =
      (extWhnfTy (fuel + 2) S A).bind fun A' =>
        match A' with
        | .sum A1 A2 => (extNormTy (fuel + 1) S A1).bind fun B1 =>
            (extNormTy (fuel + 1) S A2).bind fun B2 => some (.sum B1 B2)
        | .pi A1 A2 => (extNormTy (fuel + 1) S A1).bind fun B1 =>
            (extNormTy (fuel + 1) S A2).bind fun B2 => some (.pi B1 B2)
        | .sigma A1 A2 => (extNormTy (fuel + 1) S A1).bind fun B1 =>
            (extNormTy (fuel + 1) S A2).bind fun B2 => some (.sigma B1 B2)
        | .list A1 => (extNormTy (fuel + 1) S A1).bind fun B1 => some (.list B1)
        | _ => some A' := by
  conv =>
    lhs; unfold extNormTy; simp only [hf2, Bool.false_eq_true, ↓reduceIte]
    unfold extNormTyAux; simp only [hf2, Bool.false_eq_true, ↓reduceIte]
  cases extWhnfTy (fuel + 2) S A with
  | none => rfl
  | some A' =>
      cases A' with
      | sum A1 A2 => simp only [Option.bind, bind, extNormTyAux_succ_eq]
      | binder op A1 A2 =>
          cases op <;> simp only [Option.bind, bind, extNormTyAux_succ_eq]
      | unOp op A1 =>
          cases op with
          | list => simp only [Option.bind, bind, extNormTyAux_succ_eq]
          | susp | trunc => rfl
      | _ => rfl

private theorem extNormTyAux_red :
    ∀ (fuel : Nat) (S : Sig) {d n : Nat} {A0 A A' : Ty d n}, TyFills False A0 A →
      extNormTyAux fuel S A = some A' → TyRedFills S A0 A'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, S, _, _, _, A, A', hf, h => by
      simp only [extNormTyAux] at h
      by_cases hf2 : A.isF2Skeleton = true
      · simp only [hf2, ↓reduceIte, Option.some.injEq] at h
        subst h; exact .here hf
      · simp only [hf2] at h
        obtain ⟨Amid, hwh, h1⟩ := option_bind_some h
        obtain ⟨_, hr1, hf1⟩ := extWhnfTy_red (fuel + 1) S hf hwh
        refine .step hr1 ?_
        split at h1
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          obtain ⟨B2, hB2, h3⟩ := option_bind_some h2
          cases h3; cases hf1 with | sum hA hB =>
          obtain ⟨_, hrA, hfA⟩ := extNormTyAux_red fuel S hA hB1
          obtain ⟨_, hrB, hfB⟩ := extNormTyAux_red fuel S hB hB2
          exact ⟨_, .sum hrA hrB, .sum hfA hfB⟩
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          obtain ⟨B2, hB2, h3⟩ := option_bind_some h2
          cases h3; cases hf1 with | binder hA hB =>
          obtain ⟨_, hrA, hfA⟩ := extNormTyAux_red fuel S hA hB1
          obtain ⟨_, hrB, hfB⟩ := extNormTyAux_red fuel S hB hB2
          exact ⟨_, .pi hrA hrB, .binder hfA hfB⟩
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          obtain ⟨B2, hB2, h3⟩ := option_bind_some h2
          cases h3; cases hf1 with | binder hA hB =>
          obtain ⟨_, hrA, hfA⟩ := extNormTyAux_red fuel S hA hB1
          obtain ⟨_, hrB, hfB⟩ := extNormTyAux_red fuel S hB hB2
          exact ⟨_, .sigma hrA hrB, .binder hfA hfB⟩
        · obtain ⟨B1, hB1, h2⟩ := option_bind_some h1
          cases h2; cases hf1 with | unOp hA =>
          obtain ⟨_, hrA, hfA⟩ := extNormTyAux_red fuel S hA hB1
          exact ⟨_, .list hrA, .unOp hfA⟩
        · cases h1; exact .here hf1

/-- If the normalizer takes `A` to `A'` and `A0` is `A` with its dropped tubes filled in, then `A0`
    reduces by `TyRed` to `A'` with its dropped tubes filled in. -/
theorem extNormTy_red (fuel : Nat) (S : Sig) {d n : Nat} {A0 A A' : Ty d n}
    (hf : TyFills False A0 A) (h : extNormTy fuel S A = some A') : TyRedFills S A0 A' := by
  unfold extNormTy at h
  by_cases hf2 : A.isF2Skeleton = true
  · simp only [hf2, ↓reduceIte, Option.some.injEq] at h
    subst h; exact .here hf
  · simp only [hf2] at h
    exact extNormTyAux_red fuel S hf h

/-- The normalized type equals the source type, although the normalizer may have dropped tubes. -/
theorem extNormTy_sound {S : Sig} (hSig : SigWf S) {fuel : Nat} {d n : Nat} {Γ : Ctx d n}
    {A0 A A' : Ty d n} (hf : TyFills False A0 A) (h : extNormTy fuel S A = some A')
    (hwf : TyWf S [] Γ A0) : TyEq S [] Γ A0 A' ∧ TyWf S [] Γ A' := by
  obtain ⟨B, hr, hfB⟩ := extNormTy_red fuel S hf h
  obtain ⟨hAB, hB⟩ := hr.sound hSig hwf
  have hBA := hB.fills_closed hSig hfB
  exact ⟨hAB.trans hBA, (hBA.tyWfs hSig).2⟩

end Feijoa.Extract
