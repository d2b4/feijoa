import Feijoa.Kernel.Outcome

/-!
# Fuel-Bounded Weak-Head Reduction & Subject Reduction (`Feijoa.Kernel.Eval`)

Implements:
1. Total, zero-fuel neutral type synthesis `synthNeutralTy` (used to reduce
   open `PathP` endpoints `p @ 0 ↦ a0` and `p @ 1 ↦ a1` for arbitrary neutrals
   such as `(h x) @ 0` in `Funext.fj`) with `synthNeutralTy_sound`.
2. Fuel-bounded weak-head normalizer `whnfTm` with configurable transparent
   δ-unfolding (`unfoldConst : Bool`) for lazy conversion.
3. Full subject reduction `whnfTm_sound`: if `HasType S Γ t T` and
   `whnfTm fuel unfoldConst S Γ t = .ok t'`, then `TmEq S Γ t t' T ∧ HasType S Γ t' T`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Structural Neutral Type Synthesis (Zero Fuel) -/

/-- Synthesizes the declarative type of a neutral/synthesizable term directly
    from `(S, Γ)` without needing fuel (used for open `PathP` endpoint reduction). -/
def synthNeutralTy (S : Sig) {d n : Nat} (Γ : Ctx d n) : Tm d n → Option (Ty d n)
  | .var x => some (Γ.lookup x)
  | .const c => (S.lookup c).map (fun decl => decl.ty.closedShift)
  | .emptyRec C t => some (C.tsubst1 t)
  | .boolRec C t _ _ => some (C.tsubst1 t)
  | .natRec C _ _ t => some (C.tsubst1 t)
  | .sumRec C _ _ t => some (C.tsubst1 t)
  | .app f u =>
      match synthNeutralTy S Γ f with
      | some (.pi _ B) => some (B.tsubst1 u)
      | _ => none
  | .fst p =>
      match synthNeutralTy S Γ p with
      | some (.sigma A _) => some A
      | _ => none
  | .snd p =>
      match synthNeutralTy S Γ p with
      | some (.sigma _ B) => some (B.tsubst1 (.fst p))
      | _ => none
  | .papp p r =>
      match synthNeutralTy S Γ p with
      | some (.pathP A _ _) => some (A.dsubst1 r)
      | _ => none
  | .ann _ A => some A
  | _ => none

theorem synthNeutralTy_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n} :
    ∀ {t : Tm d n} {T T' : Ty d n},
      HasType S Γ t T → synthNeutralTy S Γ t = some T' → TyEq S Γ T' T
  | .var _, _, _, ht, hs => by
      cases hs; exact ht.inv_var hSig
  | .const c, _, _, ht, hs => by
      obtain ⟨decl, hc, hEq⟩ := ht.inv_const hSig
      simp only [synthNeutralTy, hc, Option.map_some, Option.some.injEq] at hs
      subst hs; exact hEq
  | .emptyRec _ _, _, _, ht, hs => by
      cases hs; exact (ht.inv_emptyRec hSig).2.2
  | .boolRec _ _ _ _, _, _, ht, hs => by
      cases hs; exact (ht.inv_boolRec hSig).2.2.2.2
  | .natRec _ _ _ _, _, _, ht, hs => by
      cases hs; exact (ht.inv_natRec hSig).2.2.2.2
  | .sumRec _ _ _ _, _, _, ht, hs => by
      cases hs
      obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := ht.inv_sumRec hSig
      exact hEq
  | .app f u, _, _, ht, hs => by
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      simp only [synthNeutralTy] at hs
      cases hsf : synthNeutralTy S Γ f with
      | none => rw [hsf] at hs; cases hs
      | some Tf =>
          rw [hsf] at hs
          cases Tf with
          | pi A' B' =>
              cases hs
              have hPiEq := synthNeutralTy_sound hSig hf hsf
              obtain ⟨hAA', hBB'⟩ := hPiEq.pi_inj hSig
              have hu' : HasType S Γ u A' := .conv hu hAA'.sym
              exact (hBB'.tsubst1 hu.ctxWf hu').trans hEq
          | _ => cases hs
  | .fst p, _, _, ht, hs => by
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      simp only [synthNeutralTy] at hs
      cases hsp : synthNeutralTy S Γ p with
      | none => rw [hsp] at hs; cases hs
      | some Tp =>
          rw [hsp] at hs
          cases Tp with
          | sigma A' B' =>
              cases hs
              have hSigEq := synthNeutralTy_sound hSig hp hsp
              exact (hSigEq.sigma_inj hSig).1.trans hEq
          | _ => cases hs
  | .snd p, _, _, ht, hs => by
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      simp only [synthNeutralTy] at hs
      cases hsp : synthNeutralTy S Γ p with
      | none => rw [hsp] at hs; cases hs
      | some Tp =>
          rw [hsp] at hs
          cases Tp with
          | sigma A' B' =>
              cases hs
              have hSigEq := synthNeutralTy_sound hSig hp hsp
              obtain ⟨hAA', hBB'⟩ := hSigEq.sigma_inj hSig
              have hfst : HasType S Γ (.fst p) A' := .conv (.fst hp) hAA'.sym
              exact (hBB'.tsubst1 hp.ctxWf hfst).trans hEq
          | _ => cases hs
  | .papp p r, _, _, ht, hs => by
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      simp only [synthNeutralTy] at hs
      cases hsp : synthNeutralTy S Γ p with
      | none => rw [hsp] at hs; cases hs
      | some Tp =>
          rw [hsp] at hs
          cases Tp with
          | pathP A' a0' a1' =>
              cases hs
              have hPathEq := synthNeutralTy_sound hSig hp hsp
              exact ((hPathEq.pathP_inj hSig).1.dsubst1 r).trans hEq
          | _ => cases hs
  | .ann _ _, _, _, ht, hs => by
      cases hs; exact (ht.inv_ann hSig).2.2
  | .tt, _, _, _, hs | .true, _, _, _, hs | .false, _, _, _, hs | .zero, _, _, _, hs
  | .succ _, _, _, _, hs | .inl _, _, _, _, hs | .inr _, _, _, _, hs | .lam _ _, _, _, _, hs
  | .pair _ _, _, _, _, hs | .plam _, _, _, _, hs => nomatch hs

/-! ## 2. Fuel-Bounded Weak-Head Normalizer (`whnfTm`) -/

/-- Helper for `papp p' r` when `p'` is not a `plam`. -/
def whnfPappNeutral (S : Sig) {d n : Nat} (Γ : Ctx d n) (p' : Tm d n) (r : Dim d) :
    Option (Tm d n) :=
  match r with
  | .zero =>
      match synthNeutralTy S Γ p' with
      | some (.pathP _ a0 _) => some a0
      | _ => none
  | .one =>
      match synthNeutralTy S Γ p' with
      | some (.pathP _ _ a1) => some a1
      | _ => none
  | .var _ => none

/-- Fuel-bounded weak-head normalizer for `F1` terms.
    When `unfoldConst = true`, transparent `defDecl` constants unfold;
    eliminator heads always reduce with `unfoldConst = true`. -/
def whnfTm : Nat → Bool → Sig → {d n : Nat} → Ctx d n → Tm d n → CheckOutcome (Tm d n)
  | 0, _, _, _, _, _, _ => .outOfFuel .whnf
  | fuel + 1, unfoldConst, S, _, _, Γ, t =>
      match t with
      | .const c =>
          if unfoldConst then
            match S.lookup c with
            | some ⟨_, .defDecl body⟩ => whnfTm fuel true S Γ body.closedShift
            | _ => .ok (.const c)
          else .ok (.const c)
      | .ann e _ => whnfTm fuel unfoldConst S Γ e
      | .app f u =>
          (whnfTm fuel true S Γ f).bind fun f' =>
            match f' with
            | .lam _ body => whnfTm fuel unfoldConst S Γ (body.tsubst1 u)
            | _ => .ok (.app f' u)
      | .fst p =>
          (whnfTm fuel true S Γ p).bind fun p' =>
            match p' with
            | .pair a _ => whnfTm fuel unfoldConst S Γ a
            | _ => .ok (.fst p')
      | .snd p =>
          (whnfTm fuel true S Γ p).bind fun p' =>
            match p' with
            | .pair _ b => whnfTm fuel unfoldConst S Γ b
            | _ => .ok (.snd p')
      | .papp p r =>
          (whnfTm fuel true S Γ p).bind fun p' =>
            match p' with
            | .plam body => whnfTm fuel unfoldConst S Γ (body.dsubst1 r)
            | _ =>
                match whnfPappNeutral S Γ p' r with
                | some e => whnfTm fuel unfoldConst S Γ e
                | none => .ok (.papp p' r)
      | .boolRec C s u0 u1 =>
          (whnfTm fuel true S Γ s).bind fun s' =>
            match s' with
            | .true => whnfTm fuel unfoldConst S Γ u0
            | .false => whnfTm fuel unfoldConst S Γ u1
            | _ => .ok (.boolRec C s' u0 u1)
      | .natRec C z step s =>
          (whnfTm fuel true S Γ s).bind fun s' =>
            match s' with
            | .zero => whnfTm fuel unfoldConst S Γ z
            | .succ k => whnfTm fuel unfoldConst S Γ (step.tsubst2 k (.natRec C z step k))
            | _ => .ok (.natRec C z step s')
      | .sumRec C u v s =>
          (whnfTm fuel true S Γ s).bind fun s' =>
            match s' with
            | .inl a => whnfTm fuel unfoldConst S Γ (u.tsubst1 a)
            | .inr b => whnfTm fuel unfoldConst S Γ (v.tsubst1 b)
            | _ => .ok (.sumRec C u v s')
      | _ => .ok t

/-! ## 3. Subject Reduction & Soundness (`whnfTm_sound`) -/

private theorem whnfPappNeutral_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {p' e : Tm d n} {r : Dim d} {A : Ty (d + 1) n} {a0 a1 : Tm d n}
    (hp' : HasType S Γ p' (.pathP A a0 a1))
    (h : whnfPappNeutral S Γ p' r = some e) :
    TmEq S Γ (.papp p' r) e (A.dsubst1 r) := by
  cases r with
  | zero =>
      simp only [whnfPappNeutral] at h
      cases hst : synthNeutralTy S Γ p' with
      | none => rw [hst] at h; cases h
      | some Tp =>
          rw [hst] at h
          cases Tp with
          | pathP A' a0' a1' =>
              cases h
              have hPathEq := synthNeutralTy_sound hSig hp' hst
              have hp'' : HasType S Γ p' (.pathP A' e a1') := .conv hp' hPathEq.sym
              exact .conv (.papp_zero hp'') ((hPathEq.pathP_inj hSig).1.dsubst1 .zero)
          | _ => cases h
  | one =>
      simp only [whnfPappNeutral] at h
      cases hst : synthNeutralTy S Γ p' with
      | none => rw [hst] at h; cases h
      | some Tp =>
          rw [hst] at h
          cases Tp with
          | pathP A' a0' a1' =>
              cases h
              have hPathEq := synthNeutralTy_sound hSig hp' hst
              have hp'' : HasType S Γ p' (.pathP A' a0' e) := .conv hp' hPathEq.sym
              exact .conv (.papp_one hp'') ((hPathEq.pathP_inj hSig).1.dsubst1 .one)
          | _ => cases h
  | var _ => simp only [whnfPappNeutral] at h; cases h

/-- Helper: given a single step `TmEq S Γ t mid T`, compose with an IH call on `mid`. -/
private theorem whnf_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n}
    {t mid t' : Tm d n} {T : Ty d n}
    (hstep : TmEq S Γ t mid T)
    (ih : HasType S Γ mid T → TmEq S Γ mid t' T ∧ HasType S Γ t' T) :
    TmEq S Γ t t' T ∧ HasType S Γ t' T := by
  have hmid := (hstep.hasTypes hSig).2
  let ⟨heq, ht'⟩ := ih hmid
  exact ⟨hstep.trans heq, ht'⟩

theorem whnfTm_sound {S : Sig} (hSig : SigWf S) :
    ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Γ : Ctx d n} {t t' : Tm d n} {T : Ty d n},
      HasType S Γ t T →
      whnfTm fuel unfoldConst S Γ t = .ok t' →
      TmEq S Γ t t' T ∧ HasType S Γ t' T
  | 0, _, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, unfoldConst, d, n, Γ, t, t', T, ht, h => by
      cases t with
      | const c =>
          simp only [whnfTm] at h
          cases unfoldConst with
          | true =>
              simp only [↓reduceIte] at h
              obtain ⟨decl, hc, hTyEq⟩ := ht.inv_const hSig
              rw [hc] at h
              cases decl with
              | mk A kind =>
                  cases kind with
                  | defDecl body =>
                      have hstep : TmEq S Γ (.const c) body.closedShift T :=
                        .conv (.const_delta ht.ctxWf hc) hTyEq
                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel true hm h)
                  | opaqueDecl _ => cases h; exact ⟨.refl ht, ht⟩
                  | axiomDecl => cases h; exact ⟨.refl ht, ht⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases h; exact ⟨.refl ht, ht⟩
      | ann e A =>
          simp only [whnfTm] at h
          obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
          have hstep : TmEq S Γ (.ann e A) e T := .conv (.ann_beta hA he) hTyEq
          exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
      | app f u =>
          simp only [whnfTm] at h
          obtain ⟨f', hf_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
          obtain ⟨hfEq, hf'⟩ := whnfTm_sound hSig fuel true hf hf_ok
          have hCong : TmEq S Γ (.app f u) (.app f' u) T :=
            .conv (.app_cong hfEq (.refl hu)) hTyEq
          cases f' with
          | lam A' body =>
              obtain ⟨B', hA', hbody, hPiEq⟩ := hf'.inv_lam hSig
              obtain ⟨hA'A, hB'B⟩ := hPiEq.pi_inj hSig
              have hu' : HasType S Γ u A' := .conv hu hA'A.sym
              have hBeta : TmEq S Γ (.app (.lam A' body) u) (body.tsubst1 u) (B'.tsubst1 u) :=
                .pi_beta hA' hbody hu'
              have hBConv : TyEq S Γ (B'.tsubst1 u) T :=
                (hB'B.tsubst1 hu.ctxWf hu').trans hTyEq
              have hstep : TmEq S Γ (.app f u) (body.tsubst1 u) T :=
                hCong.trans (.conv hBeta hBConv)
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | fst p =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Γ (.fst p) (.fst p') T := .conv (.fst_cong hpEq) hTyEq
          cases p' with
          | pair a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Γ (.fst (.pair a b)) a T :=
                .conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | snd p =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Γ (.snd p) (.snd p') T := .conv (.snd_cong hpEq) hTyEq
          cases p' with
          | pair a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, hB'B⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Γ (.snd (.pair a b)) b (B'.tsubst1 a) :=
                .sigma_snd_beta hA' hB' ha hb
              have hBwf := (hSigEq.tyWfs hSig).2
              have hBwf2 : TyWf S (.snoc Γ A) B := by cases hBwf with | sigma _ hB => exact hB
              have hFstPair : TmEq S Γ (.fst (.pair a b)) a A :=
                .conv (.sigma_fst_beta hA' hB' ha hb) hA'A
              have hFstP : TmEq S Γ (.fst p) a A := (TmEq.fst_cong hpEq).trans hFstPair
              have hBConv1 : TyEq S Γ (B'.tsubst1 a) (B.tsubst1 a) := hB'B.tsubst1 ha.ctxWf ha
              have hBConv2 : TyEq S Γ (B.tsubst1 (.fst p)) (B.tsubst1 a) :=
                TyEq.tsubst1_cong hp.ctxWf hBwf2 (.fst hp) hFstP
              have hBConv : TyEq S Γ (B'.tsubst1 a) T :=
                hBConv1.trans (hBConv2.sym.trans hTyEq)
              exact whnf_step hSig (hCong.trans (.conv hBeta hBConv))
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | papp p r =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Γ (.papp p r) (.papp p' r) T := .conv (.papp_cong r hpEq) hTyEq
          cases p' with
          | plam body =>
              obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
              have hA'A := (hPathEq.pathP_inj hSig).1
              have hBeta : TmEq S Γ (.papp (.plam body) r) (body.dsubst1 r) T :=
                .conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases hne : whnfPappNeutral S Γ _ r with
              | none => rw [hne] at h; cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
              | some e =>
                  rw [hne] at h
                  have hEnd := TmEq.conv (whnfPappNeutral_sound hSig hp' hne) hTyEq
                  exact whnf_step hSig (hCong.trans hEnd)
                    (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
      | boolRec C s u0 u1 =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, h0, h1, hTyEq⟩ := ht.inv_boolRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Γ (.boolRec C s u0 u1) (.boolRec C s' u0 u1) T :=
            .conv (.boolRec_cong (.refl hC) hsEq (.refl h0) (.refl h1)) hTyEq
          have hCConv : TyEq S Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | true =>
              have hBeta : TmEq S Γ (.boolRec C .true u0 u1) u0 T :=
                .conv (.boolRec_true hC h0 h1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | false =>
              have hBeta : TmEq S Γ (.boolRec C .false u0 u1) u1 T :=
                .conv (.boolRec_false hC h0 h1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | natRec C z step s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hz, hstep, hs, hTyEq⟩ := ht.inv_natRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Γ (.natRec C z step s) (.natRec C z step s') T :=
            .conv (.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) hsEq) hTyEq
          have hCConv : TyEq S Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | zero =>
              have hBeta : TmEq S Γ (.natRec C z step .zero) z T :=
                .conv (.natRec_zero hC hz hstep) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | succ k =>
              have hk : HasType S Γ k .nat := (hs'.inv_succ hSig).1
              have hBeta : TmEq S Γ (.natRec C z step (.succ k)) (step.tsubst2 k (.natRec C z step k)) T :=
                .conv (.natRec_succ hC hz hstep hk) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | sumRec C u v s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hA, hB, hC, hu, hv, hs, hTyEq⟩ := ht.inv_sumRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Γ (.sumRec C u v s) (.sumRec C u v s') T :=
            .conv (.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hsEq) hTyEq
          have hCConv : TyEq S Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | inl a =>
              obtain ⟨A', B', _, _, ha, hSumEq⟩ := hs'.inv_inl hSig
              have ha' : HasType S Γ a A := .conv ha (hSumEq.sum_inj hSig).1
              have hBeta : TmEq S Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) T :=
                .conv (.sumRec_inl hA hB hC hu hv ha') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | inr b =>
              obtain ⟨A', B', _, _, hb, hSumEq⟩ := hs'.inv_inr hSig
              have hb' : HasType S Γ b B := .conv hb (hSumEq.sum_inj hSig).2
              have hBeta : TmEq S Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) T :=
                .conv (.sumRec_inr hA hB hC hu hv hb') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | var _ | emptyRec _ _ | tt | true | false | zero | succ _ | inl _ | inr _
      | lam _ _ | pair _ _ | plam _ =>
          cases h; exact ⟨.refl ht, ht⟩

end Feijoa.Kernel
