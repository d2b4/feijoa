import Feijoa.Kernel.Check
import Feijoa.Frontend.Resolve.Elab

namespace Feijoa.Frontend

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel

/-! ## 5. Syntactic Dependencies & Transitive Assumption Ledger -/

mutual
  /-- Direct `DeclId` references occurring syntactically in a core type. -/
  def tyDeps {d n : Nat} : Ty d n → List DeclId
    | .empty | .unit | .bool | .nat | .u _ | .s1 => []
    | .el a => tmDeps a
    | .glue _ T e B => tyDeps T ++ tmDeps e ++ tyDeps B
    | .sum A B => tyDeps A ++ tyDeps B
    | .pi A B => tyDeps A ++ tyDeps B
    | .sigma A B => tyDeps A ++ tyDeps B
    | .pathP A a0 a1 => tyDeps A ++ tmDeps a0 ++ tmDeps a1
    | .list A => tyDeps A
    | .susp A => tyDeps A
    | .trunc A => tyDeps A
    | .id A a0 a1 => tyDeps A ++ tmDeps a0 ++ tmDeps a1
    | .quot A R => tyDeps A ++ tyDeps R
    | .pushout A B C f g => tyDeps A ++ tyDeps B ++ tyDeps C ++ tmDeps f ++ tmDeps g

  /-- Direct `DeclId` references occurring syntactically in a core term. -/
  def tmDeps {d n : Nat} : Tm d n → List DeclId
    | .var _ => []
    | .const c _ => [c]
    | .emptyRec C t => tyDeps C ++ tmDeps t
    | .tt | .true | .false | .zero | .natLit _ => []
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ => []
    | .cSum a b | .cPi a b | .cSigma a b => tmDeps a ++ tmDeps b
    | .cPathP a a0 a1 => tmDeps a ++ tmDeps a0 ++ tmDeps a1
    | .cGlue _ t e b => tmDeps t ++ tmDeps e ++ tmDeps b
    | .lift a => tmDeps a
    | .glueTm _ T e B t a => tyDeps T ++ tmDeps e ++ tyDeps B ++ tmDeps t ++ tmDeps a
    | .unglue _ e B g => tmDeps e ++ tyDeps B ++ tmDeps g
    | .boolRec C t u0 u1 => tyDeps C ++ tmDeps t ++ tmDeps u0 ++ tmDeps u1
    | .succ t => tmDeps t
    | .natRec C z s t => tyDeps C ++ tmDeps z ++ tmDeps s ++ tmDeps t
    | .inl t | .inr t | .fst t | .snd t | .plam t | .papp t _ => tmDeps t
    | .sumRec C u v t => tyDeps C ++ tmDeps u ++ tmDeps v ++ tmDeps t
    | .lam A t => tyDeps A ++ tmDeps t
    | .app f u | .pair f u => tmDeps f ++ tmDeps u
    | .ann t A => tmDeps t ++ tyDeps A
    | .abort => []
    | .split _ t _ u => tmDeps t ++ tmDeps u
    | .com A _ _ _ t b | .fhcom A _ _ _ t b => tyDeps A ++ tmDeps t ++ tmDeps b
    | .nil => []
    | .cons h t => tmDeps h ++ tmDeps t
    | .listRec C z c xs => tyDeps C ++ tmDeps z ++ tmDeps c ++ tmDeps xs
    | .cList a => tmDeps a
    | .base | .loop _ => []
    | .s1Rec C b l x => tyDeps C ++ tmDeps b ++ tmDeps l ++ tmDeps x
    | .north | .south => []
    | .merid a _ => tmDeps a
    | .suspRec C nT sT m x => tyDeps C ++ tmDeps nT ++ tmDeps sT ++ tmDeps m ++ tmDeps x
    | .cSusp a => tmDeps a
    | .inTrunc a => tmDeps a
    | .squash x y _ => tmDeps x ++ tmDeps y
    | .truncRec C f sq x => tyDeps C ++ tmDeps f ++ tmDeps sq ++ tmDeps x
    | .cTrunc a => tmDeps a
    | .idIn _ p => tmDeps p
    | .idRec A a0 C dTerm e => tyDeps A ++ tmDeps a0 ++ tyDeps C ++ tmDeps dTerm ++ tmDeps e
    | .cId a a0 a1 => tmDeps a ++ tmDeps a0 ++ tmDeps a1
    | .quotIn a => tmDeps a
    | .quotEq a0 a1 rel _ => tmDeps a0 ++ tmDeps a1 ++ tmDeps rel
    | .quotTrunc x y p q _ _ => tmDeps x ++ tmDeps y ++ tmDeps p ++ tmDeps q
    | .quotRec C f eq tr x => tyDeps C ++ tmDeps f ++ tmDeps eq ++ tmDeps tr ++ tmDeps x
    | .cQuot a r => tmDeps a ++ tmDeps r
    | .inlP a | .inrP a => tmDeps a
    | .glueP f g c _ => tmDeps f ++ tmDeps g ++ tmDeps c
    | .pushoutRec M fl fr fg x => tyDeps M ++ tmDeps fl ++ tmDeps fr ++ tmDeps fg ++ tmDeps x
    | .cPushout a b c f g => tmDeps a ++ tmDeps b ++ tmDeps c ++ tmDeps f ++ tmDeps g
    | .coeHit A _ _ b => tyDeps A ++ tmDeps b
end

/-- Direct `DeclId` references occurring in a core declaration's type or body. -/
def declDeps (d : Decl) : List DeclId :=
  match d.kind with
  | .defDecl body => tyDeps d.ty ++ tmDeps body
  | .opaqueDecl body => tyDeps d.ty ++ tmDeps body
  | .axiomDecl => tyDeps d.ty

mutual
  private theorem tyDeps_dsubst {k d n : Nat} (σ : DSub k d) :
      ∀ (A : Ty d n), tyDeps (A.dsubst σ) = tyDeps A
    | .empty | .unit | .bool | .nat | .u _ | .s1 => rfl
    | .el a => by simp [Ty.dsubst, tyDeps, tmDeps_dsubst σ a]
    | .glue _ T e B => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ T, tmDeps_dsubst σ e, tyDeps_dsubst σ B]
    | .sum A B | .pi A B | .sigma A B => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A, tyDeps_dsubst σ B]
    | .pathP A a0 a1 => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
    | .list A => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A]
    | .susp A => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A]
    | .trunc A => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A]
    | .id A a0 a1 => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
    | .quot A R => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A, tyDeps_dsubst σ R]
    | .pushout A B C f g => by
        simp [Ty.dsubst, tyDeps, tyDeps_dsubst σ A, tyDeps_dsubst σ B, tyDeps_dsubst σ C,
          tmDeps_dsubst σ f, tmDeps_dsubst σ g]

  private theorem tmDeps_dsubst {k d n : Nat} (σ : DSub k d) :
      ∀ (t : Tm d n), tmDeps (t.dsubst σ) = tmDeps t
    | .var _ | .const _ _ | .tt | .true | .false | .zero | .natLit _ | .abort
    | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cU _ _ | .cS1 _ | .base | .loop _
    | .north | .south => rfl
    | .cSum a b | .cPi a b | .cSigma a b => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a, tmDeps_dsubst σ b]
    | .cPathP a a0 a1 => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst (DSub.lift σ) a, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
    | .cGlue _ t e b => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ t, tmDeps_dsubst σ e, tmDeps_dsubst σ b]
    | .lift a => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a]
    | .glueTm _ T e B t a => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ T, tmDeps_dsubst σ e, tyDeps_dsubst σ B,
          tmDeps_dsubst σ t, tmDeps_dsubst σ a]
    | .unglue _ e B g => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ e, tyDeps_dsubst σ B, tmDeps_dsubst σ g]
    | .emptyRec C t | .lam C t => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ t]
    | .boolRec C t u0 u1 => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ t, tmDeps_dsubst σ u0, tmDeps_dsubst σ u1]
    | .succ t | .inl t | .inr t | .fst t | .snd t | .papp t _ | .merid t _ | .cSusp t
    | .inTrunc t | .cTrunc t | .quotIn t | .inlP t | .inrP t => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ t]
    | .plam t => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst (DSub.lift σ) t]
    | .natRec C z s t | .sumRec C z s t => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ z, tmDeps_dsubst σ s, tmDeps_dsubst σ t]
    | .app f u | .pair f u | .split _ f _ u => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ f, tmDeps_dsubst σ u]
    | .ann t A => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ t, tyDeps_dsubst σ A]
    | .com A _ _ _ t b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst (DSub.lift σ) t, tmDeps_dsubst σ b]
    | .fhcom A _ _ _ t b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ A, tmDeps_dsubst (DSub.lift σ) t, tmDeps_dsubst σ b]
    | .nil => rfl
    | .cons h t => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ h, tmDeps_dsubst σ t]
    | .listRec C z c xs => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ z, tmDeps_dsubst σ c, tmDeps_dsubst σ xs]
    | .cList a => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a]
    | .s1Rec C b l x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ b, tmDeps_dsubst (DSub.lift σ) l,
          tmDeps_dsubst σ x]
    | .suspRec C nT sT m x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ nT, tmDeps_dsubst σ sT,
          tmDeps_dsubst (DSub.lift σ) m, tmDeps_dsubst σ x]
    | .squash x y _ => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ x, tmDeps_dsubst σ y]
    | .truncRec C f sq x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ f, tmDeps_dsubst σ sq, tmDeps_dsubst σ x]
    | .idIn _ p => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ p]
    | .idRec A a0 C dTerm e => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ A, tmDeps_dsubst σ a0, tyDeps_dsubst σ C,
          tmDeps_dsubst σ dTerm, tmDeps_dsubst σ e]
    | .cId a a0 a1 => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1]
    | .quotEq a0 a1 rel _ => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a0, tmDeps_dsubst σ a1, tmDeps_dsubst σ rel]
    | .quotTrunc x y p q _ _ => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ x, tmDeps_dsubst σ y, tmDeps_dsubst σ p, tmDeps_dsubst σ q]
    | .quotRec C f eq tr x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ C, tmDeps_dsubst σ f, tmDeps_dsubst σ eq,
          tmDeps_dsubst σ tr, tmDeps_dsubst σ x]
    | .cQuot a r => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a, tmDeps_dsubst σ r]
    | .glueP f g c _ => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ f, tmDeps_dsubst σ g, tmDeps_dsubst σ c]
    | .pushoutRec M fl fr fg x => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst σ M, tmDeps_dsubst σ fl, tmDeps_dsubst σ fr,
          tmDeps_dsubst (DSub.lift σ) fg, tmDeps_dsubst σ x]
    | .cPushout a b c f g => by
        simp [Tm.dsubst, tmDeps, tmDeps_dsubst σ a, tmDeps_dsubst σ b, tmDeps_dsubst σ c,
          tmDeps_dsubst σ f, tmDeps_dsubst σ g]
    | .coeHit A _ _ b => by
        simp [Tm.dsubst, tmDeps, tyDeps_dsubst (DSub.lift σ) A, tmDeps_dsubst σ b]
end

mutual
  private theorem elabTy_deps_lt {syms : List SymEntry} {curMod : ModName}
      {impMods : List ModName} {lctx : List Name} {bound : Nat}
      (hB : ∀ e ∈ syms, e.declId < bound) :
      ∀ {dctx tctx : List Name} {se : SExpr} {A : Ty dctx.length tctx.length},
        ElabTy syms curMod impMods lctx dctx tctx se A →
        ∀ dep ∈ tyDeps A, dep < bound
    | _, _, _, _, .empty, _, h => nomatch h
    | _, _, _, _, .unit, _, h => nomatch h
    | _, _, _, _, .bool, _, h => nomatch h
    | _, _, _, _, .nat, _, h => nomatch h
    | _, _, _, _, .sum hA hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hB' dep h2
    | _, _, _, _, .pi hA hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hB' dep h2
    | _, _, _, _, .sigma hA hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hB' dep h2
    | _, _, _, _, .pathP hA ha0 ha1, dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ha0 dep h2
        · exact elabTm_deps_lt hB ha1 dep h3
    | _, _, _, _, .u _, _, h => nomatch h
    | _, _, _, _, .el ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .glue _ hT he hB', dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hT dep h1
        · exact elabTm_deps_lt hB he dep h2
        · exact elabTy_deps_lt hB hB' dep h3
    | _, _, _, _, .list hA, dep, h => elabTy_deps_lt hB hA dep h
    | _, _, _, _, .s1, _, h => nomatch h
    | _, _, _, _, .susp hA, dep, h => elabTy_deps_lt hB hA dep h
    | _, _, _, _, .trunc hA, dep, h => elabTy_deps_lt hB hA dep h
    | _, _, _, _, .id hA h0 h1, dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (h1' | h2') | h3'
        · exact elabTy_deps_lt hB hA dep h1'
        · exact elabTm_deps_lt hB h0 dep h2'
        · exact elabTm_deps_lt hB h1 dep h3'
    | _, _, _, _, .quot hA hR, dep, h => by
        simp only [tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTy_deps_lt hB hR dep h2
    | _, _, _, _, .pushout hA hBB hC hf hg, dep, h => by
        simp only [tyDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTy_deps_lt hB hBB dep h2
        · exact elabTy_deps_lt hB hC dep h3
        · exact elabTm_deps_lt hB hf dep h4
        · exact elabTm_deps_lt hB hg dep h5

  private theorem elabTm_deps_lt {syms : List SymEntry} {curMod : ModName}
      {impMods : List ModName} {lctx : List Name} {bound : Nat}
      (hB : ∀ e ∈ syms, e.declId < bound) :
      ∀ {dctx tctx : List Name} {se : SExpr} {t : Tm dctx.length tctx.length},
        ElabTm syms curMod impMods lctx dctx tctx se t →
        ∀ dep ∈ tmDeps t, dep < bound
    | _, _, _, _, .var_local _, _, h => nomatch h
    | _, _, _, _, .var_global _ hres _, dep, h => by
        simp only [tmDeps, List.mem_singleton] at h
        subst h
        obtain ⟨e, he, hc⟩ := hres.mem_syms
        rw [← hc]; exact hB e he
    | _, _, _, _, .qvar hres _, dep, h => by
        simp only [tmDeps, List.mem_singleton] at h
        subst h
        obtain ⟨e, he, hc⟩ := hres.mem_syms
        rw [← hc]; exact hB e he
    | _, _, _, _, .emptyRec hC ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hC dep h1
        | inr h2 => exact elabTm_deps_lt hB ht dep h2
    | _, _, _, _, .tt, _, h => nomatch h
    | _, _, _, _, .true, _, h => nomatch h
    | _, _, _, _, .false, _, h => nomatch h
    | _, _, _, _, .boolRec hC ht hu0 hu1, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hu0 dep h3
        · exact elabTm_deps_lt hB hu1 dep h4
    | _, _, _, _, .zero, _, h => nomatch h
    | _, _, _, _, .natLit _, _, h => nomatch h
    | _, _, _, _, .succ ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .natRec hC hz hs ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hz dep h2
        · exact elabTm_deps_lt hB hs dep h3
        · exact elabTm_deps_lt hB ht dep h4
    | _, _, _, _, .inl ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .inr ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .sumRec hC hu hv ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hu dep h2
        · exact elabTm_deps_lt hB hv dep h3
        · exact elabTm_deps_lt hB ht dep h4
    | _, _, _, _, .lam hA ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB ht dep h2
    | _, _, _, _, .app hf hu, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB hf dep h1
        | inr h2 => exact elabTm_deps_lt hB hu dep h2
    | _, _, _, _, .pair ht hu, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ht dep h1
        | inr h2 => exact elabTm_deps_lt hB hu dep h2
    | _, _, _, _, .fst hp, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .snd hp, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .plam ht, dep, h => elabTm_deps_lt hB ht dep h
    | _, _, _, _, .papp hp _, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .abort, _, h => nomatch h
    | _, _, _, _, .split _ ht _ hu, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ht dep h1
        | inr h2 => exact elabTm_deps_lt hB hu dep h2
    | _, _, _, _, .com hA _ _ _ ht hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .fhcom hA _ _ _ ht hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .coe hA _ _ hb, dep, h => by
        simp only [Tm.coe, tmDeps, List.append_nil, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .hcom hA _ _ _ ht hb, dep, h => by
        simp only [Tm.hcom, tmDeps, tyDeps_dsubst, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB ht dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .ann ht hA, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ht dep h1
        | inr h2 => exact elabTy_deps_lt hB hA dep h2
    | _, _, _, _, .cEmpty _, _, h | _, _, _, _, .cUnit _, _, h | _, _, _, _, .cBool _, _, h
    | _, _, _, _, .cNat _, _, h | _, _, _, _, .cU _ _, _, h => nomatch h
    | _, _, _, _, .cSum ha hb, dep, h | _, _, _, _, .cPi ha hb, dep, h
    | _, _, _, _, .cSigma ha hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ha dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .cPathP ha ha0 ha1, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB ha dep h1
        · exact elabTm_deps_lt hB ha0 dep h2
        · exact elabTm_deps_lt hB ha1 dep h3
    | _, _, _, _, .cGlue _ ht he hb, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB ht dep h1
        · exact elabTm_deps_lt hB he dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .lift ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .glueTm _ hT he ht hB' ha, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hT dep h1
        · exact elabTm_deps_lt hB he dep h2
        · exact elabTy_deps_lt hB hB' dep h3
        · exact elabTm_deps_lt hB ht dep h4
        · exact elabTm_deps_lt hB ha dep h5
    | _, _, _, _, .unglue _ he hB' hg, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB he dep h1
        · exact elabTy_deps_lt hB hB' dep h2
        · exact elabTm_deps_lt hB hg dep h3
    | _, _, _, _, .nil, _, h => nomatch h
    | _, _, _, _, .cons hh ht, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB hh dep h1
        | inr h2 => exact elabTm_deps_lt hB ht dep h2
    | _, _, _, _, .listRec hC hz hc hxs, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hz dep h2
        · exact elabTm_deps_lt hB hc dep h3
        · exact elabTm_deps_lt hB hxs dep h4
    | _, _, _, _, .cList ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .cS1 _, _, h => nomatch h
    | _, _, _, _, .base, _, h => nomatch h
    | _, _, _, _, .loop _, _, h => nomatch h
    | _, _, _, _, .s1Rec hC hb hl hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hb dep h2
        · exact elabTm_deps_lt hB hl dep h3
        · exact elabTm_deps_lt hB hx dep h4
    | _, _, _, _, .cSusp ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .north, _, h => nomatch h
    | _, _, _, _, .south, _, h => nomatch h
    | _, _, _, _, .merid ha _, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .suspRec hC hn hs hm hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hn dep h2
        · exact elabTm_deps_lt hB hs dep h3
        · exact elabTm_deps_lt hB hm dep h4
        · exact elabTm_deps_lt hB hx dep h5
    | _, _, _, _, .coeSusp hA _ _ hb, dep, h => by
        simp only [tmDeps, tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .cTrunc ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .inTrunc ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .squash hx hy _, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB hx dep h1
        | inr h2 => exact elabTm_deps_lt hB hy dep h2
    | _, _, _, _, .truncRec hC hf hsq hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hf dep h2
        · exact elabTm_deps_lt hB hsq dep h3
        · exact elabTm_deps_lt hB hx dep h4
    | _, _, _, _, .coeTrunc hA _ _ hb, dep, h => by
        simp only [tmDeps, tyDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTy_deps_lt hB hA dep h1
        | inr h2 => exact elabTm_deps_lt hB hb dep h2
    | _, _, _, _, .cId ha h0 h1, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1' | h2') | h3'
        · exact elabTm_deps_lt hB ha dep h1'
        · exact elabTm_deps_lt hB h0 dep h2'
        · exact elabTm_deps_lt hB h1 dep h3'
    | _, _, _, _, .idIn _ hp, dep, h => elabTm_deps_lt hB hp dep h
    | _, _, _, _, .idRec hA h0 hC hd he, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTm_deps_lt hB h0 dep h2
        · exact elabTy_deps_lt hB hC dep h3
        · exact elabTm_deps_lt hB hd dep h4
        · exact elabTm_deps_lt hB he dep h5
    | _, _, _, _, .coeId hA h0 h1 _ _ hb, dep, h => by
        simp only [tmDeps, tyDeps, List.mem_append] at h
        rcases h with ((h1' | h2') | h3') | h4'
        · exact elabTy_deps_lt hB hA dep h1'
        · exact elabTm_deps_lt hB h0 dep h2'
        · exact elabTm_deps_lt hB h1 dep h3'
        · exact elabTm_deps_lt hB hb dep h4'
    | _, _, _, _, .cQuot ha hr, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        cases h with
        | inl h1 => exact elabTm_deps_lt hB ha dep h1
        | inr h2 => exact elabTm_deps_lt hB hr dep h2
    | _, _, _, _, .quotIn ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .quotEq h0 h1 hrel _, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1' | h2') | h3'
        · exact elabTm_deps_lt hB h0 dep h1'
        · exact elabTm_deps_lt hB h1 dep h2'
        · exact elabTm_deps_lt hB hrel dep h3'
    | _, _, _, _, .quotTrunc hx hy hp hq _ _, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with ((h1 | h2) | h3) | h4
        · exact elabTm_deps_lt hB hx dep h1
        · exact elabTm_deps_lt hB hy dep h2
        · exact elabTm_deps_lt hB hp dep h3
        · exact elabTm_deps_lt hB hq dep h4
    | _, _, _, _, .quotRec hC hf heq htr hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hC dep h1
        · exact elabTm_deps_lt hB hf dep h2
        · exact elabTm_deps_lt hB heq dep h3
        · exact elabTm_deps_lt hB htr dep h4
        · exact elabTm_deps_lt hB hx dep h5
    | _, _, _, _, .coeQuot hA hR _ _ hb, dep, h => by
        simp only [tmDeps, tyDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTy_deps_lt hB hR dep h2
        · exact elabTm_deps_lt hB hb dep h3
    | _, _, _, _, .cPushout ha hb hc hf hg, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTm_deps_lt hB ha dep h1
        · exact elabTm_deps_lt hB hb dep h2
        · exact elabTm_deps_lt hB hc dep h3
        · exact elabTm_deps_lt hB hf dep h4
        · exact elabTm_deps_lt hB hg dep h5
    | _, _, _, _, .inlP ha, dep, h => elabTm_deps_lt hB ha dep h
    | _, _, _, _, .inrP hb, dep, h => elabTm_deps_lt hB hb dep h
    | _, _, _, _, .glueP hf hg hc _, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact elabTm_deps_lt hB hf dep h1
        · exact elabTm_deps_lt hB hg dep h2
        · exact elabTm_deps_lt hB hc dep h3
    | _, _, _, _, .pushoutRec hM hfl hfr hfg hx, dep, h => by
        simp only [tmDeps, List.mem_append] at h
        rcases h with (((h1 | h2) | h3) | h4) | h5
        · exact elabTy_deps_lt hB hM dep h1
        · exact elabTm_deps_lt hB hfl dep h2
        · exact elabTm_deps_lt hB hfr dep h3
        · exact elabTm_deps_lt hB hfg dep h4
        · exact elabTm_deps_lt hB hx dep h5
    | _, _, _, _, .coePushout hA hBB hC hf hg _ _ hb, dep, h => by
        simp only [tmDeps, tyDeps, List.mem_append] at h
        rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
        · exact elabTy_deps_lt hB hA dep h1
        · exact elabTy_deps_lt hB hBB dep h2
        · exact elabTy_deps_lt hB hC dep h3
        · exact elabTm_deps_lt hB hf dep h4
        · exact elabTm_deps_lt hB hg dep h5
        · exact elabTm_deps_lt hB hb dep h6
end

private theorem elabDecl_deps_lt {syms : List SymEntry} {curMod : ModName}
    {impMods : List ModName} {bound : Nat}
    (hB : ∀ e ∈ syms, e.declId < bound)
    {sd : SDecl} {d : Decl} (hElab : ElaboratesDecl syms curMod impMods sd d) :
    ∀ dep ∈ declDeps d, dep < bound := by
  cases hElab with
  | defDecl _ _ _ hTy hBody | opaqueDecl _ _ _ hTy hBody | theoremDecl _ _ _ hTy hBody =>
      intro dep hmem
      simp only [declDeps, List.mem_append] at hmem
      cases hmem with
      | inl h1 => exact elabTy_deps_lt hB hTy dep h1
      | inr h2 => exact elabTm_deps_lt hB hBody dep h2
  | axiomDecl _ _ _ hTy =>
      intro dep hmem
      exact elabTy_deps_lt hB hTy dep hmem

/-- Constructive `DeclId` list membership. -/
def memId (c : DeclId) : List DeclId → Bool
  | [] => false
  | x :: xs => if c = x then true else memId c xs

theorem memId_true_iff {c : DeclId} : ∀ {xs : List DeclId}, memId c xs = true ↔ c ∈ xs
  | [] => by simp [memId]
  | x :: xs => by
      simp only [memId, List.mem_cons]
      by_cases h : c = x
      · subst h; simp
      · simp [h, memId_true_iff]

/-- Deduplicating insertion into a `DeclId` list. -/
def insertId (c : DeclId) (xs : List DeclId) : List DeclId :=
  if memId c xs then xs else c :: xs

theorem mem_insertId_iff {a c : DeclId} {xs : List DeclId} :
    a ∈ insertId c xs ↔ a = c ∨ a ∈ xs := by
  unfold insertId
  cases hm : memId c xs with
  | true =>
      have hc : c ∈ xs := memId_true_iff.mp hm
      simp only [↓reduceIte]
      constructor
      · exact Or.inr
      · rintro (rfl | ha)
        · exact hc
        · exact ha
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

/-- Deduplicating union of two `DeclId` lists. -/
def unionIds : List DeclId → List DeclId → List DeclId
  | [], ys => ys
  | x :: xs, ys => unionIds xs (insertId x ys)

theorem mem_unionIds_iff {a : DeclId} :
    ∀ {xs ys : List DeclId}, a ∈ unionIds xs ys ↔ a ∈ xs ∨ a ∈ ys
  | [], ys => by simp [unionIds]
  | x :: xs, ys => by
      simp only [unionIds, mem_unionIds_iff, mem_insertId_iff, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- Look up the cached transitive axiom list for `c` in `ledger`. -/
def lookupAssumptions : List (DeclId × List DeclId) → DeclId → List DeclId
  | [], _ => []
  | (k, v) :: rest, c => if c = k then v else lookupAssumptions rest c

theorem lookupAssumptions_cons_eq (k : DeclId) (v : List DeclId)
    (rest : List (DeclId × List DeclId)) :
    lookupAssumptions ((k, v) :: rest) k = v := by
  simp [lookupAssumptions]

theorem lookupAssumptions_cons_ne {k c : DeclId} (hne : c ≠ k)
    (v : List DeclId) (rest : List (DeclId × List DeclId)) :
    lookupAssumptions ((k, v) :: rest) c = lookupAssumptions rest c := by
  simp [lookupAssumptions, hne]

/-- Collect the union of transitive assumptions across a list of direct dependencies. -/
def collectDepAssumps (ledger : List (DeclId × List DeclId)) :
    List DeclId → List DeclId → List DeclId
  | [], acc => acc
  | dep :: rest, acc => collectDepAssumps ledger rest (unionIds (lookupAssumptions ledger dep) acc)

private theorem mem_collectDepAssumps_iff {ledger : List (DeclId × List DeclId)} {a : DeclId} :
    ∀ {deps acc : List DeclId},
      a ∈ collectDepAssumps ledger deps acc ↔
        (∃ dep ∈ deps, a ∈ lookupAssumptions ledger dep) ∨ a ∈ acc
  | [], acc => by simp [collectDepAssumps]
  | dep0 :: rest, acc => by
      simp only [collectDepAssumps, mem_collectDepAssumps_iff, mem_unionIds_iff]
      constructor
      · rintro (⟨dep, hmem, ha⟩ | (ha0 | hacc))
        · exact Or.inl ⟨dep, List.mem_cons_of_mem dep0 hmem, ha⟩
        · exact Or.inl ⟨dep0, List.mem_cons_self .., ha0⟩
        · exact Or.inr hacc
      · rintro (⟨dep, hmem, ha⟩ | hacc)
        · cases List.mem_cons.mp hmem with
          | inl heq => subst heq; exact Or.inr (Or.inl ha)
          | inr htail => exact Or.inl ⟨dep, htail, ha⟩
        · exact Or.inr (Or.inr hacc)

/-- Compute the transitive axiom list for a new declaration `d` at index `c`. -/
def computeDeclAssumps (ledger : List (DeclId × List DeclId)) (c : DeclId) (d : Decl) :
    List DeclId :=
  let depAssumps := collectDepAssumps ledger (declDeps d) []
  match d.kind with
  | .axiomDecl => insertId c depAssumps
  | _ => depAssumps

/-- Soundness and completeness of the transitive assumption ledger for `S`:
    1. Every recorded assumption is an `axiomDecl` in `S`.
    2. Every `axiomDecl` records itself.
    3. Every declaration inherits all assumptions of every declaration it references. -/
def AssumptionsSound (S : Sig) (ledger : List (DeclId × List DeclId)) : Prop :=
  (∀ c a, a ∈ lookupAssumptions ledger c → ∃ ty u, S.lookup a = some ⟨ty, .axiomDecl, u⟩) ∧
  (∀ c ty u, S.lookup c = some ⟨ty, .axiomDecl, u⟩ → c ∈ lookupAssumptions ledger c) ∧
  (∀ c d dep a, S.lookup c = some d → dep ∈ declDeps d →
    a ∈ lookupAssumptions ledger dep → a ∈ lookupAssumptions ledger c)

private theorem assumptionsSound_nil : AssumptionsSound .nil [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ h; simp [lookupAssumptions] at h
  · intro _ _ _ h; cases h
  · intro _ _ _ _ h; cases h

private theorem assumptionsSound_snoc {S : Sig} {ledger : List (DeclId × List DeclId)} {d : Decl}
    (hSound : AssumptionsSound S ledger)
    (hSigDeps : ∀ c d', S.lookup c = some d' → ∀ dep ∈ declDeps d', dep < S.len)
    (hNewDeps : ∀ dep ∈ declDeps d, dep < S.len) :
    AssumptionsSound (S.snoc d) ((S.len, computeDeclAssumps ledger S.len d) :: ledger) := by
  obtain ⟨hAllAx, hSelfAx, hClosed⟩ := hSound
  let v := computeDeclAssumps ledger S.len d
  have hv_mem : ∀ a, a ∈ v ↔
      (d.kind = .axiomDecl ∧ a = S.len) ∨
      (∃ dep ∈ declDeps d, a ∈ lookupAssumptions ledger dep) := by
    intro a
    change a ∈ computeDeclAssumps ledger S.len d ↔ _
    unfold computeDeclAssumps
    cases hk : d.kind with
    | axiomDecl =>
        simp only [mem_insertId_iff, mem_collectDepAssumps_iff, List.not_mem_nil, or_false,
          true_and]
    | defDecl _ | opaqueDecl _ =>
        simp only [mem_collectDepAssumps_iff, List.not_mem_nil, or_false, reduceCtorEq, false_and,
          false_or]
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: every recorded assumption is an axiom in `S.snoc d`
    intro c a ha
    by_cases hc : c = S.len
    · subst hc
      rw [lookupAssumptions_cons_eq] at ha
      cases (hv_mem a).mp ha with
      | inl hax =>
          obtain ⟨hk, rfl⟩ := hax
          refine ⟨d.ty, d.levelParams, ?_⟩
          rw [Sig.lookup_snoc_eq]
          cases d; simp only at hk; subst hk; rfl
      | inr hdep =>
          obtain ⟨dep, _, haDep⟩ := hdep
          obtain ⟨ty, u, hLook⟩ := hAllAx dep a haDep
          exact ⟨ty, u, Sig.lookup_snoc_of_some hLook⟩
    · rw [lookupAssumptions_cons_ne hc] at ha
      obtain ⟨ty, u, hLook⟩ := hAllAx c a ha
      exact ⟨ty, u, Sig.lookup_snoc_of_some hLook⟩
  · -- Clause 2: every axiom records itself
    intro c ty u hLook
    by_cases hc : c = S.len
    · subst hc
      rw [Sig.lookup_snoc_eq] at hLook
      injection hLook with hd
      rw [lookupAssumptions_cons_eq]
      exact (hv_mem S.len).mpr (Or.inl ⟨by rw [hd], rfl⟩)
    · rw [Sig.lookup_snoc_of_ne hc] at hLook
      rw [lookupAssumptions_cons_ne hc]
      exact hSelfAx c ty u hLook
  · -- Clause 3: closed under syntactic references
    intro c d' dep a hLook hDep haDep
    by_cases hc : c = S.len
    · subst hc
      rw [Sig.lookup_snoc_eq] at hLook
      injection hLook with hd; subst hd
      have hDepNe : dep ≠ S.len := Nat.ne_of_lt (hNewDeps dep hDep)
      rw [lookupAssumptions_cons_ne hDepNe] at haDep
      rw [lookupAssumptions_cons_eq]
      exact (hv_mem a).mpr (Or.inr ⟨dep, hDep, haDep⟩)
    · rw [Sig.lookup_snoc_of_ne hc] at hLook
      have hDepNe : dep ≠ S.len := Nat.ne_of_lt (hSigDeps c d' hLook dep hDep)
      rw [lookupAssumptions_cons_ne hDepNe] at haDep
      rw [lookupAssumptions_cons_ne hc]
      exact hClosed c d' dep a hLook hDep haDep

/-! ## 6. Complete Multi-Module Checker & 6-Clause Soundness Theorem -/

/-- Verified record of one elaborated and kernel-checked top-level declaration. -/
structure CheckedDecl where
  mod : ModName
  source : SDecl
  declId : DeclId
  core : Decl
  symsBefore : List SymEntry
  impMods : List ModName
  assumptions : List DeclId
  deriving DecidableEq, Repr

/-- Complete verified output of `checkCharModules`. -/
structure CheckCharReport where
  modules : List SModule
  decls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)
  deriving DecidableEq, Repr

/-- Exact source-order sequence of `(moduleName, SDecl)` across a module list. -/
def allSourceDecls (mods : List SModule) : List (ModName × SDecl) :=
  mods.foldr (fun m acc => (m.decls.map (fun d => (m.name, d))) ++ acc) []

/-- Internal accumulator state while checking modules and declarations in order. -/
structure CheckState where
  revDecls : List CheckedDecl
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)

def initCheckState : CheckState :=
  { revDecls := [], syms := [], sig := .nil, ledger := [] }

/-- Elaborate, kernel-check, and record one top-level declaration. -/
def checkOneDecl (fuel : Nat) (curMod : ModName) (impMods : List ModName)
    (st : CheckState) (sd : SDecl) : Except FrontErr CheckState :=
  if hasDecl st.syms curMod sd.name then
    .error (.duplicateDecl sd.span curMod sd.name)
  else do
    let coreDecl ← (elabDecl st.syms curMod impMods sd).mapError (.inModule curMod)
    match checkDecl fuel st.sig coreDecl with
    | .error kerr => .error (.kernelError sd.span curMod sd.name kerr)
    | .outOfFuel stage => .error (.kernelOutOfFuel sd.span curMod sd.name stage)
    | .ok () =>
        let c := st.sig.len
        let assumps := computeDeclAssumps st.ledger c coreDecl
        let cd : CheckedDecl := {
          mod := curMod
          source := sd
          declId := c
          core := coreDecl
          symsBefore := st.syms
          impMods := impMods
          assumptions := assumps
        }
        let entry : SymEntry := {
          mod := curMod
          name := sd.name
          declId := c
          kind := sd.kind
        }
        .ok {
          revDecls := cd :: st.revDecls
          syms := entry :: st.syms
          sig := st.sig.snoc coreDecl
          ledger := (c, assumps) :: st.ledger
        }

/-- Check all declarations of a single module in exact source order. -/
def checkModDecls (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr CheckState
  | st, [] => .ok st
  | st, sd :: rest => do
      let st' ← checkOneDecl fuel curMod impMods st sd
      checkModDecls fuel curMod impMods st' rest

/-- Check a topologically ordered list of modules in exact order. -/
def checkModList (fuel : Nat) : CheckState → List SModule → Except FrontErr CheckState
  | st, [] => .ok st
  | st, m :: rest => do
      let st' ← checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls
      checkModList fuel st' rest

/-- Complete state invariant maintained across `checkOneDecl`, `checkModDecls`, and `checkModList`. -/
private structure StateInv (modsAll : List SModule) (st : CheckState) : Prop where
  sigWf : SigWf st.sig
  lenEq : st.sig.len = st.revDecls.length
  symsLt : ∀ e ∈ st.syms, e.declId < st.sig.len
  symsUnique : ∀ e1 ∈ st.syms, ∀ e2 ∈ st.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2
  symsMatch : ∀ e ∈ st.syms, ∃ cd ∈ st.revDecls,
    cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧ cd.source.kind = e.kind
  sigDepsLt : ∀ c d, st.sig.lookup c = some d → ∀ dep ∈ declDeps d, dep < st.sig.len
  assumps : AssumptionsSound st.sig st.ledger
  declsOk : ∀ cd ∈ st.revDecls,
    st.sig.lookup cd.declId = some cd.core ∧
    cd.assumptions = lookupAssumptions st.ledger cd.declId ∧
    ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
    (∃ m ∈ modsAll, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)

private theorem stateInv_init (modsAll : List SModule) : StateInv modsAll initCheckState where
  sigWf := .nil
  lenEq := rfl
  symsLt := fun _ h => nomatch h
  symsUnique := fun _ h => nomatch h
  symsMatch := fun _ h => nomatch h
  sigDepsLt := fun _ _ h => nomatch h
  assumps := assumptionsSound_nil
  declsOk := fun _ h => nomatch h

private theorem checkOneDecl_sound {modsAll : List SModule} {fuel : Nat}
    {m : SModule} (hm : m ∈ modsAll)
    {st st' : CheckState} {sd : SDecl}
    (hInv : StateInv modsAll st)
    (h : checkOneDecl fuel m.name (m.imports.map Prod.snd) st sd = .ok st') :
    StateInv modsAll st' ∧
    st'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
      st.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++ [(m.name, sd)] := by
  unfold checkOneDecl at h
  cases hdup : hasDecl st.syms m.name sd.name with
  | true =>
      rw [hdup] at h
      simp only [↓reduceIte] at h
      cases h
  | false =>
      rw [hdup] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨coreDecl, hElabMap, h1⟩ := except_bind_ok h
      have hElab : elabDecl st.syms m.name (m.imports.map Prod.snd) sd = .ok coreDecl := by
        cases h0 : elabDecl st.syms m.name (m.imports.map Prod.snd) sd with
        | error e => simp [h0, Except.mapError] at hElabMap
        | ok c => simp [h0, Except.mapError] at hElabMap; exact congrArg Except.ok hElabMap
      cases hchk : checkDecl fuel st.sig coreDecl with
      | error kerr => rw [hchk] at h1; cases h1
      | outOfFuel stage => rw [hchk] at h1; cases h1
      | ok u =>
          cases u
          rw [hchk] at h1
          injection h1 with hst; subst hst
          have hElabRel := elabDecl_sound hElab
          have hNewDeps := elabDecl_deps_lt hInv.symsLt hElabRel
          have hFreshDecl := hasDecl_false_iff.mp hdup
          refine ⟨?_, ?_⟩
          · refine {
              sigWf := checkDecl_sound hInv.sigWf fuel coreDecl hchk
              lenEq := by simp [Sig.len_snoc, hInv.lenEq]
              symsLt := ?_
              symsUnique := ?_
              symsMatch := ?_
              sigDepsLt := ?_
              assumps := assumptionsSound_snoc hInv.assumps hInv.sigDepsLt hNewDeps
              declsOk := ?_
            }
            · intro e he
              rw [Sig.len_snoc]
              cases List.mem_cons.mp he with
              | inl heq => subst heq; exact Nat.lt_succ_self _
              | inr htail => exact Nat.lt_succ_of_lt (hInv.symsLt e htail)
            · intro e1 he1 e2 he2 hmod hnm
              cases List.mem_cons.mp he1 with
              | inl h1 =>
                  subst h1
                  cases List.mem_cons.mp he2 with
                  | inl h2 => subst h2; rfl
                  | inr ht2 =>
                      exact False.elim (hFreshDecl e2 ht2 hmod.symm hnm.symm)
              | inr ht1 =>
                  cases List.mem_cons.mp he2 with
                  | inl h2 =>
                      subst h2
                      exact False.elim (hFreshDecl e1 ht1 hmod hnm)
                  | inr ht2 =>
                      exact hInv.symsUnique e1 ht1 e2 ht2 hmod hnm
            · intro e he
              cases List.mem_cons.mp he with
              | inl heq =>
                  subst heq
                  exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
              | inr htail =>
                  obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e htail
                  exact ⟨cd, List.mem_cons_of_mem _ hcd, h1, h2, h3, h4⟩
            · intro c d' hLook dep hDep
              rw [Sig.len_snoc]
              by_cases hc : c = st.sig.len
              · subst hc
                rw [Sig.lookup_snoc_eq] at hLook
                injection hLook with hd; subst hd
                exact Nat.lt_succ_of_lt (hNewDeps dep hDep)
              · rw [Sig.lookup_snoc_of_ne hc] at hLook
                exact Nat.lt_succ_of_lt (hInv.sigDepsLt c d' hLook dep hDep)
            · intro cd hcd
              cases List.mem_cons.mp hcd with
              | inl heq =>
                  subst heq
                  refine ⟨Sig.lookup_snoc_eq st.sig coreDecl, ?_, hElabRel, ⟨m, hm, rfl, rfl⟩⟩
                  exact (lookupAssumptions_cons_eq st.sig.len _ st.ledger).symm
              | inr htail =>
                  obtain ⟨hLook, hAss, hEl, hMod⟩ := hInv.declsOk cd htail
                  have hlt := Sig.lookup_lt hLook
                  refine ⟨Sig.lookup_snoc_of_some hLook, ?_, hEl, hMod⟩
                  rw [lookupAssumptions_cons_ne (Nat.ne_of_lt hlt)]
                  exact hAss
          · simp [List.reverse_cons, List.map_append]

private theorem checkModDecls_sound {modsAll : List SModule} {fuel : Nat}
    {m : SModule} (hm : m ∈ modsAll) :
    ∀ {ds : List SDecl} {st st' : CheckState},
      StateInv modsAll st →
      checkModDecls fuel m.name (m.imports.map Prod.snd) st ds = .ok st' →
      StateInv modsAll st' ∧
      st'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
        st.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++
          ds.map (fun d => (m.name, d))
  | [], st, st', hInv, h => by
      simp only [checkModDecls, Except.ok.injEq] at h
      subst h
      exact ⟨hInv, by simp⟩
  | sd :: rest, st, st', hInv, h => by
      simp only [checkModDecls] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      obtain ⟨hInv1, hMap1⟩ := checkOneDecl_sound hm hInv h1
      obtain ⟨hInv2, hMap2⟩ := checkModDecls_sound hm hInv1 h2
      refine ⟨hInv2, ?_⟩
      rw [hMap2, hMap1, List.append_assoc]
      rfl

private theorem checkModList_sound {modsAll : List SModule} {fuel : Nat} :
    ∀ {mods : List SModule} {st st' : CheckState},
      (∀ m ∈ mods, m ∈ modsAll) →
      StateInv modsAll st →
      checkModList fuel st mods = .ok st' →
      StateInv modsAll st' ∧
      st'.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) =
        st.revDecls.reverse.map (fun cd => (cd.mod, cd.source)) ++ allSourceDecls mods
  | [], st, st', _, hInv, h => by
      simp only [checkModList, Except.ok.injEq] at h
      subst h
      exact ⟨hInv, by simp [allSourceDecls]⟩
  | m :: rest, st, st', hsub, hInv, h => by
      simp only [checkModList] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      have hm : m ∈ modsAll := hsub m (List.mem_cons_self ..)
      have hrest : ∀ m' ∈ rest, m' ∈ modsAll := fun m' hm' =>
        hsub m' (List.mem_cons_of_mem m hm')
      obtain ⟨hInv1, hMap1⟩ := checkModDecls_sound hm hInv h1
      obtain ⟨hInv2, hMap2⟩ := checkModList_sound hrest hInv1 h2
      refine ⟨hInv2, ?_⟩
      rw [hMap2, hMap1, List.append_assoc]
      rfl

/-- Build a `CheckCharReport` from a checked module list and final `CheckState`. -/
def reportOfCheckState (mods : List SModule) (st : CheckState) : CheckCharReport :=
  { modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger }

/-- Exact bind-composition for `checkModDecls` across concatenated declaration lists. -/
theorem checkModDecls_append (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    ∀ (st : CheckState) (ds1 ds2 : List SDecl),
      checkModDecls fuel curMod impMods st (ds1 ++ ds2) =
        (checkModDecls fuel curMod impMods st ds1 >>= fun st1 =>
          checkModDecls fuel curMod impMods st1 ds2)
  | _, [], _ => by simp [checkModDecls, bind, Except.bind]
  | st, sd :: rest, ds2 => by
      simp only [List.cons_append, checkModDecls, bind, Except.bind]
      cases h1 : checkOneDecl fuel curMod impMods st sd with
      | error e => rfl
      | ok st1 => exact checkModDecls_append fuel curMod impMods st1 rest ds2

/-- Exact bind-composition for `checkModList` across concatenated module lists. -/
theorem checkModList_append (fuel : Nat) :
    ∀ (st : CheckState) (ms1 ms2 : List SModule),
      checkModList fuel st (ms1 ++ ms2) =
        (checkModList fuel st ms1 >>= fun st1 => checkModList fuel st1 ms2)
  | _, [], _ => by simp [checkModList, bind, Except.bind]
  | st, m :: rest, ms2 => by
      simp only [List.cons_append, checkModList, bind, Except.bind]
      cases h1 : checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls with
      | error e => rfl
      | ok st1 => exact checkModList_append fuel st1 rest ms2

/-- Check a module's declarations while recording the verified `CheckState` snapshot
    immediately after each checked declaration (for `V3` LSP incremental prefix reuse). -/
def checkModDeclsTrace (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr (CheckState × List (SDecl × CheckState))
  | st, [] => .ok (st, [])
  | st, sd :: rest => do
      let st1 ← checkOneDecl fuel curMod impMods st sd
      let (stEnd, more) ← checkModDeclsTrace fuel curMod impMods st1 rest
      .ok (stEnd, (sd, st1) :: more)

/-- Every prefix state produced by `checkModDeclsTrace` agrees exactly with `checkModDecls`. -/
theorem checkModDeclsTrace_end_eq (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    ∀ {st stEnd : CheckState} {ds : List SDecl} {tr : List (SDecl × CheckState)},
      checkModDeclsTrace fuel curMod impMods st ds = .ok (stEnd, tr) →
      checkModDecls fuel curMod impMods st ds = .ok stEnd
  | st, stEnd, [], tr, h => by
      simp only [checkModDeclsTrace, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rfl
  | st, stEnd, sd :: rest, tr, h => by
      simp only [checkModDeclsTrace] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      obtain ⟨p, htr, h3⟩ := except_bind_ok h2
      rcases p with ⟨stEnd', more⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, _⟩ := h3
      simp only [checkModDecls, h1, bind, Except.bind]
      exact checkModDeclsTrace_end_eq fuel curMod impMods htr

/-- Check an already-parsed topologically ordered list of canonical `V1` `SModule`s
    through the verified resolver, elaborator, cubical kernel, and assumption ledger.
    Reused by the certifying `V2` front end (`Feijoa.Frontend.V2`) so `V2` inherits
    `ElaboratesDecl`, `SigWf`, `AssumptionsSound`, and symbol-table uniqueness with zero duplication. -/
def checkSModules (mods : List SModule) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModList fuel initCheckState mods
  .ok (reportOfCheckState mods st)

/-- Resume module-list checking from an already-verified prefix state `stPref` for `pref`. -/
def checkSModulesFrom (pref suffix : List SModule) (stPref : CheckState) (fuel : Nat) :
    Except FrontErr CheckCharReport := do
  let st ← checkModList fuel stPref suffix
  .ok (reportOfCheckState (pref ++ suffix) st)

/-- Resume checking within a final module `m` from an already-verified declaration prefix
    state `stDecls` (covering `deps` followed by `prefDecls` of `m`). -/
def checkDeclPrefixFrom (deps : List SModule) (m : SModule) (prefDecls tailDecls : List SDecl)
    (stDecls : CheckState) (fuel : Nat) : Except FrontErr CheckCharReport := do
  let st ← checkModDecls fuel m.name (m.imports.map Prod.snd) stDecls tailDecls
  .ok (reportOfCheckState (deps ++ [{ m with decls := prefDecls ++ tailDecls }]) st)

/-- **Canonical `V1` Module-List Checking Soundness (strictly `[propext, Quot.sound]`):**
    Whenever `checkSModules mods fuel = .ok report`, `report.modules = mods` and all
    declaration coverage, `ElaboratesDecl`, `SigWf`, and `AssumptionsSound` invariants hold. -/
theorem checkSModules_sound {mods : List SModule} {fuel : Nat} {report : CheckCharReport}
    (h : checkSModules mods fuel = .ok report) :
    report.modules = mods ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls mods ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkSModules reportOfCheckState at h
  obtain ⟨st, hMods, hEq⟩ := except_bind_ok h
  injection hEq with hrep; subst hrep
  obtain ⟨hInv, hMap⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  simp only [initCheckState, List.reverse_nil, List.map_nil, List.nil_append] at hMap
  refine ⟨rfl, ⟨hMap, ?_⟩, ?_, hInv.sigWf, ⟨hInv.assumps, ?_⟩⟩
  · simp [hInv.lenEq]
  · intro cd hcd
    obtain ⟨hLook, _, hElab, hMod⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact ⟨hLook, hElab, hMod⟩
  · intro cd hcd
    obtain ⟨_, hAss, _, _⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact hAss

/-- **Verified Module-Prefix Resumption Soundness (`V3`, ADR-16, strictly `[propext, Quot.sound]`):**
    Resuming `checkSModulesFrom` from a verified prefix state `stPref` produces the exact same
    `CheckCharReport` as checking `pref ++ suffix` from scratch, and establishes full 5-clause
    `checkSModules_sound` (`allSourceDecls`, `ElaboratesDecl`, `SigWf`, `AssumptionsSound`). -/
theorem checkSModules_resume_sound {pref suffix : List SModule} {stPref : CheckState}
    {fuel : Nat} {report : CheckCharReport}
    (hPref : checkModList fuel initCheckState pref = .ok stPref)
    (hResume : checkSModulesFrom pref suffix stPref fuel = .ok report) :
    checkSModules (pref ++ suffix) fuel = .ok report ∧
    report.modules = pref ++ suffix ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls (pref ++ suffix) ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ pref ++ suffix, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkSModulesFrom at hResume
  obtain ⟨st, hSuf, hEq⟩ := except_bind_ok hResume
  injection hEq with hrep; subst hrep
  have hFull : checkSModules (pref ++ suffix) fuel = .ok (reportOfCheckState (pref ++ suffix) st) := by
    unfold checkSModules
    rw [checkModList_append, hPref]
    simp only [bind, Except.bind, hSuf]
  exact ⟨hFull, checkSModules_sound hFull⟩

/-- **Verified Declaration-Prefix Resumption Soundness (`V3`, ADR-16, strictly `[propext, Quot.sound]`):**
    Resuming `checkDeclPrefixFrom` within module `m` (whose declarations split as `prefDecls ++ tailDecls`)
    from verified checkpoints `stDeps` and `stDecls` produces the exact same `CheckCharReport` as checking
    `deps ++ [m]` from scratch, establishing full `SigWf`, `ElaboratesDecl`, and `AssumptionsSound`. -/
theorem checkDeclPrefix_resume_sound {deps : List SModule} {m : SModule}
    {prefDecls tailDecls : List SDecl} {stDeps stDecls : CheckState}
    {fuel : Nat} {report : CheckCharReport}
    (hDecls : m.decls = prefDecls ++ tailDecls)
    (hDeps : checkModList fuel initCheckState deps = .ok stDeps)
    (hPref : checkModDecls fuel m.name (m.imports.map Prod.snd) stDeps prefDecls = .ok stDecls)
    (hResume : checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel = .ok report) :
    checkSModules (deps ++ [m]) fuel = .ok report ∧
    report.modules = deps ++ [m] ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls (deps ++ [m]) ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m' ∈ deps ++ [m], m'.name = cd.mod ∧ cd.impMods = m'.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkDeclPrefixFrom at hResume
  obtain ⟨st, hTail, hEq⟩ := except_bind_ok hResume
  injection hEq with hrep; subst hrep
  have hmEq : ({ m with decls := prefDecls ++ tailDecls } : SModule) = m := by
    cases m; simp only at hDecls; simp [hDecls]
  rw [hmEq]
  have hFull : checkSModules (deps ++ [m]) fuel = .ok (reportOfCheckState (deps ++ [m]) st) := by
    unfold checkSModules
    rw [checkModList_append, hDeps]
    simp only [bind, Except.bind, checkModList, hDecls, checkModDecls_append, hPref, hTail]
  exact ⟨hFull, checkSModules_sound hFull⟩

/-- Symbol-table uniqueness & signature correspondence for `checkSModules`. -/
theorem checkSModules_syms_sound {mods : List SModule} {fuel : Nat} {report : CheckCharReport}
    (h : checkSModules mods fuel = .ok report) :
    (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
    (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
      cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
      cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) := by
  unfold checkSModules at h
  obtain ⟨st, hMods, hEq⟩ := except_bind_ok h
  injection hEq with hrep; subst hrep
  obtain ⟨hInv, _⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  refine ⟨?_, ?_⟩
  · intro e1 he1 e2 he2 hmod hnm
    exact hInv.symsUnique e1 (List.mem_reverse.mp he1) e2 (List.mem_reverse.mp he2) hmod hnm
  · intro e he
    obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e (List.mem_reverse.mp he)
    obtain ⟨hLook, _, _, _⟩ := hInv.declsOk cd hcd
    exact ⟨cd, List.mem_reverse.mpr hcd, h1, h2, h3, h4, by rw [← h3]; exact hLook⟩

/-- Top-level pure character-stream checker: loads the acyclic import graph rooted
    at `root`, lexes and parses every module, resolves names and elaborates every
    declaration, kernel-checks every declaration under budget `fuel`, and computes
    exact per-declaration transitive assumptions. -/
def checkCharModules (files : ModName → Option (List Char)) (root : ModName)
    (fuel : Nat) : Except FrontErr CheckCharReport := do
  let mods ← loadModuleGraph (fuel + 64) files root
  let st ← checkModList fuel initCheckState mods
  .ok {
    modules := mods
    decls := st.revDecls.reverse
    syms := st.syms.reverse
    sig := st.sig
    ledger := st.ledger
  }

/-- **6-Clause End-to-End Front-End File-Checking Soundness (strictly `[propext, Quot.sound]`):**
    Whenever `checkCharModules files root fuel = .ok report`:
    1. `ModuleGraphValid files root report.modules` (finite, acyclic, complete import graph rooted at `root`).
    2. Every module in `report.modules` parses cleanly from `files` (`ParsesCharSource`).
    3. Exact source-declaration coverage: `report.decls` corresponds 1-to-1 in topological +
       source order to `allSourceDecls report.modules` (no skipped or reordered declarations),
       and `report.sig.len = report.decls.length`.
    4. Statement & body elaboration faithfulness: every checked declaration `cd ∈ report.decls`
       satisfies `ElaboratesDecl` and appears at `report.sig.lookup cd.declId = some cd.core`.
    5. Core signature validity: `Feijoa.Rules.SigWf report.sig`.
    6. Transitive assumption soundness: `AssumptionsSound report.sig report.ledger` and every
       `cd.assumptions` matches `lookupAssumptions report.ledger cd.declId`. -/
theorem checkCharModules_sound
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {report : CheckCharReport}
    (h : checkCharModules files root fuel = .ok report) :
    ModuleGraphValid files root report.modules ∧
    (∀ m ∈ report.modules, ∃ cs, files m.name = some cs ∧ ParsesCharSource cs m) ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.modules ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkCharModules at h
  obtain ⟨mods, hGraph, h1⟩ := except_bind_ok h
  obtain ⟨st, hMods, h2⟩ := except_bind_ok h1
  injection h2 with hrep; subst hrep
  have hGraphValid := loadModuleGraph_sound hGraph
  obtain ⟨hInv, hMap⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  simp only [initCheckState, List.reverse_nil, List.map_nil, List.nil_append] at hMap
  refine ⟨hGraphValid, hGraphValid.all_parse, ⟨hMap, ?_⟩, ?_, hInv.sigWf, ⟨hInv.assumps, ?_⟩⟩
  · simp [hInv.lenEq]
  · intro cd hcd
    obtain ⟨hLook, _, hElab, hMod⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact ⟨hLook, hElab, hMod⟩
  · intro cd hcd
    obtain ⟨_, hAss, _, _⟩ := hInv.declsOk cd (List.mem_reverse.mp hcd)
    exact hAss

/-- Symbol table uniqueness & signature correspondence for verified `checkCharModules` output
    (used by extraction entry-point lookup in `Feijoa.CLI.Extract`). -/
theorem checkCharModules_syms_sound
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {report : CheckCharReport}
    (h : checkCharModules files root fuel = .ok report) :
    (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
    (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
      cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
      cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) := by
  unfold checkCharModules at h
  obtain ⟨mods, _, h1⟩ := except_bind_ok h
  obtain ⟨st, hMods, h2⟩ := except_bind_ok h1
  injection h2 with hrep; subst hrep
  obtain ⟨hInv, _⟩ := checkModList_sound (fun _ hm => hm) (stateInv_init mods) hMods
  refine ⟨?_, ?_⟩
  · intro e1 he1 e2 he2 hmod hnm
    exact hInv.symsUnique e1 (List.mem_reverse.mp he1) e2 (List.mem_reverse.mp he2) hmod hnm
  · intro e he
    obtain ⟨cd, hcd, h1, h2, h3, h4⟩ := hInv.symsMatch e (List.mem_reverse.mp he)
    obtain ⟨hLook, _, _, _⟩ := hInv.declsOk cd hcd
    exact ⟨cd, List.mem_reverse.mpr hcd, h1, h2, h3, h4, by rw [← h3]; exact hLook⟩

end Feijoa.Frontend
