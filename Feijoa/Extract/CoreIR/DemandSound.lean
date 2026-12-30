import Feijoa.Extract.CoreIR.Demand
import Feijoa.Extract.CoreIR.Sound

namespace Feijoa.Extract

private theorem liftUnder_ok {Δ Γ : List IRTy} {B X : IRTy} {r : IRRen (B :: Δ) Γ}
    {σ : EnvIR Δ} {ρ : EnvIR Γ} {b : B.denote}
    (hρ : ∀ {A} (m : IRMem Γ A), EnvIR.get (r m) (b, σ) = EnvIR.get m ρ) (x : X.denote) :
    ∀ {A} (m : IRMem (X :: Γ) A),
      EnvIR.get (r.liftUnder m) ((b, x, σ) : EnvIR (B :: X :: Δ)) = EnvIR.get m ((x, ρ) : EnvIR (X :: Γ))
  | _, .here => rfl
  | _, .there m => by
      refine Eq.trans ?_ (hρ m)
      change EnvIR.get (r m).under _ = _
      generalize r m = m'
      cases m' <;> rfl

/-! ### Moving a value to its use -/

private theorem eval_force {T : IRTy} {Γ Δ : List IRTy} {A : IRTy} {full : IRRen (T :: Δ) Γ}
    {sup : IRExpr Δ T} (e : IRExpr Γ A) {δ : EnvIR Δ} {ρ : EnvIR Γ}
    (hf : ∀ {B} (m : IRMem Γ B), EnvIR.get (full m) (sup.eval δ, δ) = EnvIR.get m ρ) :
    (IRExpr.force full sup e).eval δ = e.eval ρ := by
  simp only [IRExpr.force, IRExpr.eval]
  exact IRExpr.eval_rename full e hf

private theorem under_ok {T X : IRTy} {Γ Δ : List IRTy} {full : IRRen (T :: Δ) Γ} {sup : IRExpr Δ T}
    {δ : EnvIR Δ} {ρ : EnvIR Γ} (y : X.denote)
    (hf : ∀ {B} (m : IRMem Γ B), EnvIR.get (full m) (sup.eval δ, δ) = EnvIR.get m ρ) :
    ∀ {B} (m : IRMem (X :: Γ) B),
      EnvIR.get (full.liftUnder m) ((sup.weaken1 (B := X)).eval (y, δ), y, δ) = EnvIR.get m (y, ρ)
  | _, .here => rfl
  | _, .there m => by
      rw [IRExpr.eval_weaken1]
      refine Eq.trans ?_ (hf m)
      show EnvIR.get (full m).under (sup.eval δ, y, δ) = EnvIR.get (full m) (sup.eval δ, δ)
      cases full m <;> rfl

private theorem leaf_ok {T : IRTy} {Γ Δ : List IRTy} {A : IRTy} {r : IRPRen Δ Γ} {full : IRRen (T :: Δ) Γ}
    {sup : IRExpr Δ T} (e : IRExpr Γ A) {δ : EnvIR Δ} {ρ : EnvIR Γ}
    (hr : ∀ {B} (m : IRMem Γ B) (m' : IRMem Δ B), r m = some m' → EnvIR.get m' δ = EnvIR.get m ρ)
    (hf : ∀ {B} (m : IRMem Γ B), EnvIR.get (full m) (sup.eval δ, δ) = EnvIR.get m ρ) :
    IRExpr.eval (match e.prename r with | some e' => e' | none => IRExpr.force full sup e) δ =
      e.eval ρ := by
  cases h : e.prename r with
  | none => exact eval_force e hf
  | some e' => exact IRExpr.eval_prename r e hr h

/-- `sink` keeps the value: asking for the recursive result late is asking for the same value. -/
theorem IRExpr.eval_sink {T : IRTy} {Γ Δ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (r : IRPRen Δ Γ)
    (full : IRRen (T :: Δ) Γ) (sup : IRExpr Δ T) {δ : EnvIR Δ} {ρ : EnvIR Γ}
    (hr : ∀ {B} (m : IRMem Γ B) (m' : IRMem Δ B), r m = some m' → EnvIR.get m' δ = EnvIR.get m ρ)
    (hf : ∀ {B} (m : IRMem Γ B), EnvIR.get (full m) (sup.eval δ, δ) = EnvIR.get m ρ) :
    (e.sink r full sup).eval δ = e.eval ρ := by
  induction e generalizing Δ with
  | unitLit | bLit _ | nLit _ | nil => rfl
  | var _ | natFold _ _ _ _ _ _ | natFoldFun _ _ _ _ _ _
  | listFold _ _ _ _ _ _ | listFoldFun _ _ _ _ _ _ | natFoldStop _ _ _ _ _ _
  | listFoldStop _ _ _ _ _ _ | lam _ _ =>
      unfold sink; exact leaf_ok _ hr hf
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      simp only [sink, eval, ih r full sup hr hf]
  | natOp o a b iha ihb | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      unfold sink
      split
      · rename_i h; simp only [eval, eval_prename r a hr h, ihb r full sup hr hf]
      · rename_i h; simp only [eval, eval_prename r b hr h, iha r full sup hr hf]
      · exact eval_force _ hf
  | ite c t e ihc iht ihe =>
      unfold sink
      split
      · rename_i h
        simp only [eval, eval_prename r c hr h, iht r full sup hr hf, ihe r full sup hr hf]
      · split
        · rename_i ht he
          simp only [eval, ihc r full sup hr hf, eval_prename r t hr ht, eval_prename r e hr he]
        · exact eval_force _ hf
  | natCase z s n ihz ihs ihn =>
      unfold sink
      split
      · rename_i h
        simp only [eval, eval_prename r n hr h]
        cases n.eval ρ with
        | zero => exact ihz r full sup hr hf
        | succ k => exact ihs r.lift full.liftUnder sup.weaken1 (pr_lift_ok (X := .nat) hr k) (fun m => under_ok (X := .nat) k hf m)
      · exact eval_force _ hf
  | sumCase u v s ihu ihv ihs =>
      unfold sink
      split
      · rename_i h
        simp only [eval, eval_prename r s hr h]
        cases s.eval ρ with
        | inl a => exact ihu r.lift full.liftUnder sup.weaken1 (pr_lift_ok hr a) (fun m => under_ok a hf m)
        | inr b => exact ihv r.lift full.liftUnder sup.weaken1 (pr_lift_ok hr b) (fun m => under_ok b hf m)
      · exact eval_force _ hf
  | listCase z c xs ihz ihc ihxs =>
      unfold sink
      split
      · rename_i h
        simp only [eval, eval_prename r xs hr h]
        cases xs.eval ρ with
        | nil => exact ihz r full sup hr hf
        | cons hd tl =>
            exact ihc (IRPRen.lift r.lift) (IRRen.liftUnder full.liftUnder) sup.weaken1.weaken1
              (pr_lift_ok (X := .list _) (pr_lift_ok hr hd) tl)
              (fun m => under_ok (X := .list _) tl (fun m => under_ok hd hf m) m)
      · exact eval_force _ hf
  | letIn e b ihe ihb =>
      unfold sink
      split
      · rename_i h
        simp only [eval, eval_prename r e hr h]
        exact ihb r.lift full.liftUnder sup.weaken1 (pr_lift_ok hr _) (fun m => under_ok _ hf m)
      · exact eval_force _ hf

theorem IRExpr.eval_letAt {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A)
    (ρ : EnvIR Γ) : (letAt e b).eval ρ = b.eval (e.eval ρ, ρ) := by
  unfold letAt
  split
  · rfl
  · split
    · exact eval_sink b _ _ _ (fun m m' h => by cases m <;> cases h; rfl) (fun _ => rfl)
    · refine eval_sink b _ _ _ (fun m m' h => by cases m <;> cases h; rfl) ?_
      intro B m
      cases m with
      | here => exact eval_weaken1 (B := .unit) e () ρ
      | there m => rfl

theorem IRExpr.eval_betaAt {Γ : List IRTy} {C : IRTy} (f : IRExpr Γ C) :
    ∀ {A B : IRTy} (h : C = .arr A B) (a : IRExpr Γ A) (ρ : EnvIR Γ),
      (f.betaAt h a).eval ρ = (h ▸ f).eval ρ (a.eval ρ) := by
  induction f with
  | lam b => intro A B h a ρ; cases h; exact eval_letAt a b ρ
  | letIn e f _ ih =>
      intro A B h a ρ; subst h
      show (letAt e (f.betaAt rfl a.weaken1)).eval ρ = _
      rw [eval_letAt, ih, eval_weaken1]; rfl
  | _ => intro A B h a ρ; cases h <;> rfl

theorem IRExpr.eval_beta {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A)
    (ρ : EnvIR Γ) : (f.beta a).eval ρ = f.eval ρ (a.eval ρ) :=
  eval_betaAt f rfl a ρ

/-! ### Folds -/

theorem IRExpr.eval_atEnds {A C : IRTy} {k : {Γ : List IRTy} → IRExpr Γ A → IRExpr Γ C} {K : A.denote → C.denote}
    (hk : ∀ {Γ : List IRTy} (e : IRExpr Γ A) (ρ : EnvIR Γ), (k e).eval ρ = K (e.eval ρ)) :
    ∀ {Γ : List IRTy} (e : IRExpr Γ A) (ρ : EnvIR Γ), (e.atEnds k).eval ρ = K (e.eval ρ) := by
  intro Γ e
  induction e with
  | letIn e b _ ihb => intro ρ; rw [atEnds, eval_letAt]; exact ihb hk (e.eval ρ, ρ)
  | ite c t e _ iht ihe =>
      intro ρ; simp only [atEnds, eval]
      cases c.eval ρ with
      | true => exact iht hk ρ
      | false => exact ihe hk ρ
  | natCase z s n ihz ihs _ =>
      intro ρ; simp only [atEnds, eval]
      cases n.eval ρ with
      | zero => exact ihz hk ρ
      | succ j => exact ihs hk (j, ρ)
  | sumCase u v s ihu ihv _ =>
      intro ρ; simp only [atEnds, eval]
      cases s.eval ρ with
      | inl a => exact ihu hk (a, ρ)
      | inr b => exact ihv hk (b, ρ)
  | listCase z c xs ihz ihc _ =>
      intro ρ; simp only [atEnds, eval]
      cases xs.eval ρ with
      | nil => exact ihz hk ρ
      | cons h t => exact ihc hk (t, h, ρ)
  | _ => intro ρ; exact hk _ ρ

theorem IRExpr.eval_part1 {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) (ρ : EnvIR Γ) :
    p.part1.eval ρ = (p.eval ρ).1 :=
  eval_atEnds (k := fstOf) (K := Prod.fst) (fun e _ => by unfold fstOf; split <;> rfl) p ρ

theorem IRExpr.eval_part2 {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) (ρ : EnvIR Γ) :
    p.part2.eval ρ = (p.eval ρ).2 :=
  eval_atEnds (k := sndOf) (K := Prod.snd) (fun e _ => by unfold sndOf; split <;> rfl) p ρ

theorem IRExpr.eval_listFoldOpt {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ B)
    (c : IRExpr (B :: .list A :: A :: Γ) B) (xs : IRExpr Γ (.list A)) (ρ : EnvIR Γ) :
    (listFoldOpt z c xs).eval ρ = (IRExpr.listFold z c xs).eval ρ := by
  unfold listFoldOpt
  split
  · split
    · rename_i h
      rw [lamBody?_some h]; exact listFoldFunHost_eq _ _ _
    · rfl
  · rfl

/-- A part of a step that does not use the recursive result has the same value without it. -/
private theorem eval_drop0 {Δ Γ : List IRTy} {B C : IRTy} {r : IRRen (B :: Δ) Γ} {e : IRExpr Γ C}
    {e' : IRExpr Δ C} (h : (e.rename r).prename IRPRen.drop0 = some e') {σ : EnvIR Δ} {ρ : EnvIR Γ}
    {b : B.denote} (hρ : ∀ {A} (m : IRMem Γ A), EnvIR.get (r m) (b, σ) = EnvIR.get m ρ) :
    e'.eval σ = e.eval ρ :=
  (IRExpr.eval_prename IRPRen.drop0 (e.rename r) (ρΔ := σ) (ρΓ := (b, σ))
    (fun m m' hm => by cases m with | here => cases hm | there m0 => cases hm; rfl) h).trans
    (e.eval_rename r hρ)

private theorem isVar_zero {Δ : List IRTy} {A B : IRTy} (e : IRExpr (B :: Δ) A) (h : e.isVar 0 = true) :
    ∃ hA : B = A, e = hA ▸ .var .here := by
  cases e with
  | var m =>
      cases m with
      | here => exact ⟨rfl, rfl⟩
      | there m => exact nomatch (h : (m.idx + 1 == 0) = true)
  | _ => cases h

private theorem resume_goOn {Δ : List IRTy} {B : IRTy} (e : IRExpr (B :: Δ) B) (σ : EnvIR Δ)
    (b : B.denote) : resume (e.goOn.eval σ) b = e.eval (b, σ) := by
  unfold IRExpr.goOn
  split
  · rename_i h
    obtain ⟨_, rfl⟩ := isVar_zero e h
    rfl
  · rfl

private theorem resume_rename_goOn {Δ Γ : List IRTy} {B : IRTy} (r : IRRen (B :: Δ) Γ) (e : IRExpr Γ B)
    {σ : EnvIR Δ} {ρ : EnvIR Γ} {b : B.denote}
    (hρ : ∀ {A} (m : IRMem Γ A), EnvIR.get (r m) (b, σ) = EnvIR.get m ρ) :
    resume ((false, (e.rename r).goOn).2.eval σ) b = e.eval ρ :=
  (resume_goOn _ σ b).trans (e.eval_rename r hρ)

/-- The two forms of a step agree, whatever the recursive result `b` is. -/
theorem IRExpr.eval_early {Γ : List IRTy} {B : IRTy} (e : IRExpr Γ B) :
    ∀ {Δ : List IRTy} (i : Nat) (r : IRRen (B :: Δ) Γ) {σ : EnvIR Δ} {ρ : EnvIR Γ}
      {b : B.denote} (_ : ∀ {A} (m : IRMem Γ A), EnvIR.get (r m) (b, σ) = EnvIR.get m ρ),
      resume ((e.early i r).2.eval σ) b = e.eval ρ := by
  induction e with
  | ite c t e _ iht ihe =>
      intro Δ i r σ ρ b hρ
      unfold early
      split
      · rename_i c' hc
        simp only [eval, eval_drop0 hc hρ]
        cases c.eval ρ with
        | true => exact iht i r hρ
        | false => exact ihe i r hρ
      · exact resume_rename_goOn r _ hρ
  | natCase z s n ihz ihs _ =>
      intro Δ i r σ ρ b hρ
      unfold early
      split
      · rename_i n' hn
        simp only [eval, eval_drop0 hn hρ]
        cases n.eval ρ with
        | zero => exact ihz i r hρ
        | succ k => exact ihs (i + 1) r.liftUnder (liftUnder_ok (X := .nat) hρ k)
      · exact resume_rename_goOn r _ hρ
  | sumCase u v s ihu ihv _ =>
      intro Δ i r σ ρ b hρ
      unfold early
      split
      · rename_i s' hs
        simp only [eval, eval_drop0 hs hρ]
        cases s.eval ρ with
        | inl a => exact ihu (i + 1) r.liftUnder (liftUnder_ok hρ a)
        | inr a => exact ihv (i + 1) r.liftUnder (liftUnder_ok hρ a)
      · exact resume_rename_goOn r _ hρ
  | listCase z c xs ihz ihc _ =>
      intro Δ i r σ ρ b hρ
      unfold early
      split
      · rename_i xs' hxs
        simp only [eval, eval_drop0 hxs hρ]
        cases xs.eval ρ with
        | nil => exact ihz i r hρ
        | cons h t =>
            exact ihc (i + 2) (IRRen.liftUnder (IRRen.liftUnder r))
              (liftUnder_ok (X := .list _) (liftUnder_ok hρ h) t)
      · exact resume_rename_goOn r _ hρ
  | letIn e body _ ihb =>
      intro Δ i r σ ρ b hρ
      unfold early
      split
      · rename_i e' he
        simp only [eval, eval_drop0 he hρ]
        exact ihb (i + 1) r.liftUnder (liftUnder_ok hρ (e.eval ρ))
      · exact resume_rename_goOn r _ hρ
  | _ =>
      intro Δ i r σ ρ b hρ
      unfold early
      split
      · rename_i e' he
        exact eval_drop0 he hρ
      · exact resume_rename_goOn r _ hρ

theorem IRExpr.eval_stopOpt {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (ρ : EnvIR Γ) :
    e.stopOpt.eval ρ = e.eval ρ := by
  unfold stopOpt
  split
  · rename_i z s n
    split
    · rename_i s' hs
      simp only [eval, natFoldStopHost_eq]
      congr 1; funext k ih
      have h := s.eval_early 0 (fun m => m) (σ := (k, ρ)) (ρ := (ih, k, ρ)) (b := ih) (fun _ => rfl)
      rw [hs] at h
      exact h
    · rfl
  · rename_i z c xs
    split
    · rename_i c' hc
      simp only [eval, listFoldStopHost_eq]
      congr 1; funext hd tl ih
      have h := c.eval_early 0 (fun m => m) (σ := (tl, hd, ρ)) (ρ := (ih, tl, hd, ρ)) (b := ih)
        (fun _ => rfl)
      rw [hc] at h
      exact h
    · rfl
  · rfl

/-- `optDemand` keeps the value of every expression. -/
theorem IRExpr.eval_optDemand {Γ : List IRTy} {A : IRTy} :
    ∀ (e : IRExpr Γ A) (ρ : EnvIR Γ), e.optDemand.eval ρ = e.eval ρ
  | .var _, _ | .unitLit, _ | .bLit _, _ | .nLit _, _ | .nil, _ => rfl
  | .succ e, ρ => congrArg Nat.succ (eval_optDemand e ρ)
  | .natOp o a b, ρ => by simp only [optDemand, eval, eval_optDemand a ρ, eval_optDemand b ρ]
  | .ite c t e, ρ => by
      simp only [optDemand, eval, eval_optDemand c ρ, eval_optDemand t ρ, eval_optDemand e ρ]
  | .natCase z s n, ρ => by
      simp only [optDemand, eval, eval_optDemand n ρ]
      cases n.eval ρ with
      | zero => exact eval_optDemand z ρ
      | succ k => exact eval_optDemand s (k, ρ)
  | .natFold z s n, ρ => by
      rw [optDemand, eval_stopOpt]
      simp only [eval, eval_optDemand z ρ, eval_optDemand n ρ]
      congr 1; funext k ih; exact eval_optDemand s (ih, k, ρ)
  | .natFoldFun z s n, ρ => by
      simp only [optDemand, eval, eval_optDemand z ρ, eval_optDemand n ρ]
      congr 1; funext k ih a; exact eval_optDemand s (a, ih, k, ρ)
  | .pair a b, ρ => by simp only [optDemand, eval, eval_optDemand a ρ, eval_optDemand b ρ]
  | .fst p, ρ => (eval_part1 _ ρ).trans (congrArg Prod.fst (eval_optDemand p ρ))
  | .snd p, ρ => (eval_part2 _ ρ).trans (congrArg Prod.snd (eval_optDemand p ρ))
  | .inl a, ρ => congrArg Sum.inl (eval_optDemand a ρ)
  | .inr b, ρ => congrArg Sum.inr (eval_optDemand b ρ)
  | .sumCase u v s, ρ => by
      simp only [optDemand, eval, eval_optDemand s ρ]
      cases s.eval ρ with
      | inl a => exact eval_optDemand u (a, ρ)
      | inr b => exact eval_optDemand v (b, ρ)
  | .cons h t, ρ => by simp only [optDemand, eval, eval_optDemand h ρ, eval_optDemand t ρ]
  | .listCase z c xs, ρ => by
      simp only [optDemand, eval, eval_optDemand xs ρ]
      cases xs.eval ρ with
      | nil => exact eval_optDemand z ρ
      | cons hd tl => exact eval_optDemand c (tl, hd, ρ)
  | .listFold z c xs, ρ => by
      rw [optDemand, eval_stopOpt, eval_listFoldOpt]
      simp only [eval, eval_optDemand z ρ, eval_optDemand xs ρ]
      congr 1; funext hd tl ih; exact eval_optDemand c (ih, tl, hd, ρ)
  | .listFoldFun z c xs, ρ => by
      simp only [optDemand, eval, eval_optDemand z ρ, eval_optDemand xs ρ]
      congr 1; funext hd tl ih b; exact eval_optDemand c (b, ih, tl, hd, ρ)
  | .natFoldStop z s n, ρ => by
      simp only [optDemand, eval, eval_optDemand z ρ, eval_optDemand n ρ]
      congr 1; funext k; exact eval_optDemand s (k, ρ)
  | .listFoldStop z c xs, ρ => by
      simp only [optDemand, eval, eval_optDemand z ρ, eval_optDemand xs ρ]
      congr 1; funext hd tl; exact eval_optDemand c (tl, hd, ρ)
  | .lam body, ρ => by
      simp only [optDemand, eval]; funext x; exact eval_optDemand body (x, ρ)
  | .app f u, ρ => by
      simp only [optDemand, eval, eval_beta, eval_optDemand f ρ, eval_optDemand u ρ]
  | .letIn e body, ρ => by
      simp only [optDemand, eval, eval_letAt, eval_optDemand e ρ]
      exact eval_optDemand body (e.eval ρ, ρ)

end Feijoa.Extract
