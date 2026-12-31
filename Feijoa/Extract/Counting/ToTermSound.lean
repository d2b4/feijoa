import Feijoa.Extract.Counting.CountSound
import Feijoa.Extract.Counting.ToTermDefs

/-!
# The definitions of a generated module compute what the counting program does (ADR-33)

`StepFun.term_eval`: giving each loop a name does not change what the function returns.
-/

namespace Feijoa.Extract

/-- `ρ'` has the values of the variables of `ρ` that `r` keeps. -/
structure PartRen.Agree {Δ Γ : List IRTy} (r : PartRen Δ Γ) (ρ : EnvIR Γ) (ρ' : EnvIR Δ) : Prop where
  get : ∀ {A : IRTy} (m : IRMem Γ A) (m' : IRMem Δ A), r m = some m' → EnvIR.get m' ρ' = EnvIR.get m ρ

theorem PartRen.Agree.lift {Δ Γ : List IRTy} {r : PartRen Δ Γ} {ρ : EnvIR Γ} {ρ' : EnvIR Δ}
    (h : PartRen.Agree r ρ ρ') {B : IRTy} (v : B.denote) :
    PartRen.Agree (PartRen.lift (B := B) r) (v, ρ) (v, ρ') where
  get m m' hm := by
    cases m with
    | here => cases hm; rfl
    | there m =>
        obtain ⟨m0, h0, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact h.get m m0 h0

theorem Keep.find_agree : ∀ {Δ Γ : List IRTy} (k : Keep Δ Γ) (ρ : EnvIR Γ),
    ∃ ρ' : EnvIR Δ, PartRen.Agree k.find ρ ρ' ∧
      ∀ {B : IRTy} (e : FjExpr Δ B) {Θ : List IRTy} (w : {A : IRTy} → IRMem Γ A → IRMem Θ A) (σ : EnvIR Θ),
        (∀ {A : IRTy} (m : IRMem Γ A), EnvIR.get (w m) σ = EnvIR.get m ρ) →
          ∀ f : FjExpr Θ (arrows Δ B), f.eval σ = e.lams.eval () → (k.apps w f).eval σ = e.eval ρ'
  | _, _, .nil, () => ⟨(), ⟨fun m => nomatch m⟩, fun e _ w σ _ f hf => hf⟩
  | _, _, .keep k, (v, ρ) => by
      obtain ⟨ρ', h, ha⟩ := k.find_agree ρ
      refine ⟨(v, ρ'), ⟨fun m m' hm => ?_⟩, fun e _ w σ hw f hf => ?_⟩
      · cases m with
        | here => cases hm; rfl
        | there m =>
            obtain ⟨m0, h0, rfl⟩ := Option.map_eq_some_iff.mp hm
            exact h.get m m0 h0
      · show (k.apps _ f).eval σ (EnvIR.get (w .here) σ) = _
        rw [ha e.lam (fun m => w (.there m)) σ (fun m => hw (.there m)) f hf, hw .here]
        rfl
  | _, _, .drop k, (v, ρ) => by
      obtain ⟨ρ', h, ha⟩ := k.find_agree ρ
      refine ⟨ρ', ⟨fun m m' hm => ?_⟩, fun e _ w σ hw f hf => ?_⟩
      · cases m with
        | here => cases hm
        | there m => exact h.get m m' hm
      · exact ha e (fun m => w (.there m)) σ (fun m => hw (.there m)) f hf

theorem FjExpr.restrict_eval : ∀ {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) {Δ : List IRTy} {r : PartRen Δ Γ}
    {e' : FjExpr Δ A}, e.restrict r = some e' → ∀ {ρ : EnvIR Γ} {ρ' : EnvIR Δ}, PartRen.Agree r ρ ρ' →
      e'.eval ρ' = e.eval ρ := by
  intro Γ A e
  induction e with
  | var m =>
      intro Δ r e' h ρ ρ' hr
      obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hr.get m m' hm
  | lib _ | named _ _ | unitLit | bLit _ | nLit _ | nil => intro Δ r e' h ρ ρ' hr; cases h; rfl
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r e' h ρ ρ' hr
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [eval, ih ha hr]
  | lam e ih =>
      intro Δ r e' h ρ ρ' hr
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact funext fun x => ih ha (hr.lift x)
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro Δ r e' h ρ ρ' hr
      dsimp only [restrict] at h
      split at h
      case h_2 => cases h
      next a' b' ha hb =>
      cases h
      simp only [eval, iha ha hr, ihb hb hr]
  | ite a b c iha ihb ihc =>
      intro Δ r e' h ρ ρ' hr
      dsimp only [restrict] at h
      split at h
      case h_2 => cases h
      next a' b' c' ha hb hc =>
      cases h
      simp only [eval, iha ha hr, ihb hb hr, ihc hc hr]
  | natRec a b c iha ihb ihc =>
      intro Δ r e' h ρ ρ' hr
      dsimp only [restrict] at h
      split at h
      case h_2 => cases h
      next a' b' c' ha hb hc =>
      cases h
      have hb : ∀ k ih, b'.eval (ih, k, ρ') = b.eval (ih, k, ρ) := fun k ih =>
        ihb hb (PartRen.Agree.lift (PartRen.Agree.lift (B := .nat) hr k) ih)
      simp only [eval, iha ha hr, hb, ihc hc hr]
  | sumRec a b c iha ihb ihc =>
      intro Δ r e' h ρ ρ' hr
      dsimp only [restrict] at h
      split at h
      case h_2 => cases h
      next a' b' c' ha hb hc =>
      cases h
      have ha : ∀ x, a'.eval (x, ρ') = a.eval (x, ρ) := fun x => iha ha (hr.lift x)
      have hb : ∀ x, b'.eval (x, ρ') = b.eval (x, ρ) := fun x => ihb hb (hr.lift x)
      simp only [eval, ha, hb, ihc hc hr]
  | listRec a b c iha ihb ihc =>
      intro Δ r e' h ρ ρ' hr
      dsimp only [restrict] at h
      split at h
      case h_2 => cases h
      next a' b' c' ha hb hc =>
      cases h
      have hb : ∀ x t ih, b'.eval (ih, t, x, ρ') = b.eval (ih, t, x, ρ) := fun x t ih =>
        ihb hb (PartRen.Agree.lift (PartRen.Agree.lift (B := .list _) (hr.lift x) t) ih)
      simp only [eval, iha ha hr, hb, ihc hc hr]

theorem FjExpr.define_eval {Γ : List IRTy} {A B : IRTy} (i : Nat) (body : FjExpr (A :: Γ) B) (ρ : EnvIR Γ) :
    (define i body).eval ρ = fun x => body.eval (x, ρ) := by
  unfold define
  dsimp only
  split
  · next b hb =>
      obtain ⟨ρ', h, ha⟩ := (Keep.of Γ (body.reads >>> 1)).2.find_agree ρ
      rw [ha b.lam (fun m => m) ρ (fun _ => rfl) _ rfl]
      exact funext fun x => body.restrict_eval hb (h.lift x)
  · rfl

/-! ## The translation -/

structure StepRen.Agree {Δ Γ : List IRTy} (r : StepRen Δ Γ) (ρ : EnvS Γ) (ρ' : EnvIR Δ) : Prop where
  get : ∀ {A : IRTy} (m : IRMem Γ A), EnvIR.get (r m _ rfl) ρ' = EnvS.get m ρ

theorem StepRen.Agree.lift {Δ Γ : List IRTy} {r : StepRen Δ Γ} {ρ : EnvS Γ} {ρ' : EnvIR Δ}
    (h : StepRen.Agree r ρ ρ') {X : IRTy} (v : X.withSteps.denote) :
    StepRen.Agree (StepRen.lift (X := X) r) (v, ρ) (v, ρ') where
  get m := by
    cases m with
    | here => rfl
    | there m => exact h.get m

theorem StepRen.Agree.there {Δ Γ : List IRTy} {r : StepRen Δ Γ} {ρ : EnvS Γ} {ρ' : EnvIR Δ}
    (h : StepRen.Agree r ρ ρ') {X : IRTy} (v : X.denote) : StepRen.Agree (Δ := X :: Δ) r.there ρ (v, ρ') where
  get m := h.get m

theorem StepRen.Agree.ren {Δ Γ Θ : List IRTy} {r : StepRen Δ Γ} {ρ : EnvS Γ} {ρ' : EnvIR Δ}
    (h : StepRen.Agree r ρ ρ') (q : Ren Γ Θ) : StepRen.Agree (fun m => r (q.get m)) (q.env ρ) ρ' where
  get m := (h.get (q.get m)).trans (q.get_env m ρ)

theorem FjExpr.eq_of_finished {Γ : List IRTy} {A : IRTy} {e : FjExpr Γ (.pair .nat A)} {n : Nat} {v : FjExpr Γ A}
    (h : e.finished? = some (n, v)) : e = .pair (.nLit n) v := by
  cases e with
  | pair a b => cases a with
    | nLit m => cases h; rfl
    | _ => cases h
  | _ => cases h

theorem FjExpr.eval_useValue {Γ : List IRTy} {A B : IRTy} (e : FjExpr Γ (.pair .nat A))
    (k : FjExpr (A :: Γ) (.pair .nat B)) (ρ : EnvIR Γ) : (useValue e k).eval ρ =
      ((e.eval ρ).1 + (k.eval ((e.eval ρ).2, ρ)).1, (k.eval ((e.eval ρ).2, ρ)).2) := by
  unfold useValue; split
  · next h => rw [eq_of_finished h]; rfl
  · rfl

theorem StepExpr.term_eval : ∀ {m : StepMode} {Γ : List IRTy} {A : IRTy} (e : StepExpr m Γ A) {Δ : List IRTy}
    (r : StepRen Δ Γ) (i : Nat) {ρ : EnvS Γ} {ρ' : EnvIR Δ}, StepRen.Agree r ρ ρ' →
      (e.term r i).1.eval ρ' = e.eval ρ := by
  intro m Γ A e
  induction e with
  | var m => intro Δ r i ρ ρ' h; exact h.get m
  | unitLit | bLit _ | nLit _ | nil => intro Δ r i ρ ρ' h; rfl
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | ret n e ih | tick n e ih =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, FjExpr.tickOf, FjExpr.app2, StepLib.eval, eval, ih r i h]
      try rfl
  | ofPair p ih => intro Δ r i ρ ρ' h; exact ih r i h
  | natOp o a b iha ihb | powRun a b iha ihb | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, FjExpr.natOp, FjExpr.app2, StepLib.eval, eval, iha r i h, ihb r _ h]
  | ren q e ih => intro Δ r i ρ ρ' h; exact ih _ i (h.ren q)
  | lam e ih => intro Δ r i ρ ρ' h; exact funext fun x => ih _ i (h.lift x)
  | bnd e k ihe ihk =>
      intro Δ r i ρ ρ' h
      unfold term; split
      · simp only [FjExpr.eval_useValue, eval, ihe r _ h]
        rw [ihk _ _ (h.lift _)]
      · simp only [FjExpr.eval, FjExpr.bndOf, FjExpr.app2, StepLib.eval, eval, ihe r i h]
        rw [ihk _ _ (h.lift _)]
  | ite a b c iha ihb ihc =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, iha r i h, ihb r _ h, ihc r _ h]
  | natCase z s n ihz ihs ihn =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihn r i h, ihz r _ h]
      cases n.eval ρ with
      | zero => rfl
      | succ k => exact ihs _ _ ((h.lift (X := .nat) k).there _)
  | sumCase u v s ihu ihv ihs =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihs r i h]
      cases s.eval ρ with
      | inl a => exact ihu _ _ (h.lift a)
      | inr b => exact ihv _ _ (h.lift b)
  | listCase z f xs ihz ihf ihxs =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihxs r i h, ihz r _ h]
      cases xs.eval ρ with
      | nil => rfl
      | cons a l => exact ihf _ _ (((h.lift a).lift (X := .list _) l).there _)
  | natFun z s n ihz ihs ihn =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihn r i h, FjExpr.define_eval]
      congr 1
      · exact ihz _ _ (h.there _)
      · funext k ih a
        exact ihs _ _ ((((h.there (X := .nat) _).lift (X := .nat) k).lift (X := .arr _ _) ih).lift a)
  | listFun z s n ihz ihs ihn =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihn r i h, FjExpr.define_eval]
      congr 1
      · exact ihz _ _ (h.there _)
      · funext x l ih a
        exact ihs _ _ (((((h.there (X := .list _) _).lift x).lift (X := .list _) l).lift (X := .arr _ _) ih).lift a)
  | natRec z s n ihz ihs ihn =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihn r i h, FjExpr.define_eval]
      congr 1
      · exact ihz _ _ (h.there _)
      · funext k ih
        exact ihs _ _ (((h.there (X := .nat) _).lift (X := .nat) k).lift (X := .pair .nat _) ih)
  | listRec z s n ihz ihs ihn =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihn r i h, FjExpr.define_eval]
      congr 1
      · exact ihz _ _ (h.there _)
      · funext x l ih
        exact ihs _ _ ((((h.there (X := .list _) _).lift x).lift (X := .list _) l).lift (X := .pair .nat _) ih)
  | stopFold z s n ihz ihs ihn =>
      intro Δ r i ρ ρ' h
      simp only [term, FjExpr.eval, eval, ihn r i h, FjExpr.define_eval, FjExpr.app2, StepLib.eval]
      show stopFoldS _ _ _ _ = _
      congr 1
      · exact ihz _ _ (h.there _)
      · funext k
        exact ihs _ _ ((h.there (X := .nat) _).lift (X := .nat) k)

theorem StepFun.term_eval : ∀ {Γ ins : List IRTy} {B : IRTy} (f : StepFun Γ ins B) {Δ : List IRTy}
    (r : StepRen Δ Γ) {ρ : EnvS Γ} {ρ' : EnvIR Δ}, StepRen.Agree r ρ ρ' → ∀ args : EnvS ins,
      runStepFun ins ((f.term r).1.eval ρ') args = f.eval ρ args
  | _, _, _, .body e, _, r, _, _, h, _ => e.term_eval r 0 h
  | _, _, _, .arg f, _, _, _, _, h, (a, as) => f.term_eval _ (h.lift a) as

theorem ExtractedProg.stepTerm_eval (p : ExtractedProg) (args : EnvS (p.sig.inputs.map DataTy.toIR)) :
    runStepFun _ (p.stepTerm.1.eval ()) args = p.stepFun.eval () args :=
  p.stepFun.term_eval (Δ := []) (ρ' := ()) _ ⟨fun m => nomatch m⟩ args

end Feijoa.Extract
