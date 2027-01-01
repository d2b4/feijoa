import Feijoa.Extract.CoreIR.Loops
import Feijoa.Extract.CoreIR.DemandSound

namespace Feijoa.Extract

/-! ## The passes of `Loops.lean` keep the value of a program -/

/-! ### Values put where they are used -/

/-- The variables of `Γ` have the values of the expressions that `σ` puts in for them. -/
structure IRSub.Ok {Δ Γ : List IRTy} (σ : IRSub Δ Γ) (ρΔ : EnvIR Δ) (ρΓ : EnvIR Γ) : Prop where
  get : ∀ {B : IRTy} (m : IRMem Γ B), (σ m).eval ρΔ = EnvIR.get m ρΓ

theorem IRSub.Ok.lift {Δ Γ : List IRTy} {σ : IRSub Δ Γ} {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ} (h : IRSub.Ok σ ρΔ ρΓ)
    {X : IRTy} (x : X.denote) : IRSub.Ok (IRSub.lift (B := X) σ) (x, ρΔ) (x, ρΓ) where
  get
    | .here => rfl
    | .there m => ((σ m).eval_weaken1 x ρΔ).trans (h.get m)

theorem IRExpr.eval_subst {Δ Γ : List IRTy} {A : IRTy} (σ : IRSub Δ Γ) (e : IRExpr Γ A) {ρΔ : EnvIR Δ}
    {ρΓ : EnvIR Γ} (hρ : IRSub.Ok σ ρΔ ρΓ) : (e.subst σ).eval ρΔ = e.eval ρΓ := by
  induction e generalizing Δ with
  | var m => exact hρ.get m
  | unitLit | bLit _ | nLit _ | nil => rfl
  | succ e ih => simp only [subst, eval, ih σ hρ]
  | natOp o a b iha ihb => simp only [subst, eval, iha σ hρ, ihb σ hρ]
  | ite c t e ihc iht ihe => simp only [subst, eval, ihc σ hρ, iht σ hρ, ihe σ hρ]
  | natCase z s n ihz ihs ihn =>
      simp only [subst, eval, ihn σ hρ]
      cases n.eval ρΓ with
      | zero => exact ihz σ hρ
      | succ k => exact ihs _ (hρ.lift (X := .nat) k)
  | natFold z s n ihz ihs ihn =>
      simp only [subst, eval, ihz σ hρ, ihn σ hρ]
      congr 1; funext k ih; exact ihs _ ((hρ.lift (X := .nat) k).lift ih)
  | natFoldFun z s n ihz ihs ihn =>
      simp only [subst, eval, ihz σ hρ, ihn σ hρ]
      congr 1; funext k ih a; exact ihs _ (((hρ.lift (X := .nat) k).lift (X := .arr _ _) ih).lift a)
  | pair a b iha ihb => simp only [subst, eval, iha σ hρ, ihb σ hρ]
  | fst p ihp => simp only [subst, eval, ihp σ hρ]
  | snd p ihp => simp only [subst, eval, ihp σ hρ]
  | inl a iha => simp only [subst, eval, iha σ hρ]
  | inr b ihb => simp only [subst, eval, ihb σ hρ]
  | sumCase u v s ihu ihv ihs =>
      simp only [subst, eval, ihs σ hρ]
      cases s.eval ρΓ with
      | inl a => exact ihu _ (hρ.lift a)
      | inr b => exact ihv _ (hρ.lift b)
  | cons h t ihh iht => simp only [subst, eval, ihh σ hρ, iht σ hρ]
  | listCase z c xs ihz ihc ihxs =>
      simp only [subst, eval, ihxs σ hρ]
      cases xs.eval ρΓ with
      | nil => exact ihz σ hρ
      | cons h t => exact ihc _ ((hρ.lift h).lift (X := .list _) t)
  | listFold z c xs ihz ihc ihxs =>
      simp only [subst, eval, ihz σ hρ, ihxs σ hρ]
      congr 1; funext h t ih; exact ihc _ (((hρ.lift h).lift (X := .list _) t).lift ih)
  | listFoldFun z c xs ihz ihc ihxs =>
      simp only [subst, eval, ihz σ hρ, ihxs σ hρ]
      congr 1; funext h t ih b; exact ihc _ ((((hρ.lift h).lift (X := .list _) t).lift (X := .arr _ _) ih).lift b)
  | natFoldStop z s n ihz ihs ihn =>
      simp only [subst, eval, ihz σ hρ, ihn σ hρ]
      congr 1; funext k; exact ihs _ (hρ.lift (X := .nat) k)
  | listFoldStop z c xs ihz ihc ihxs =>
      simp only [subst, eval, ihz σ hρ, ihxs σ hρ]
      congr 1; funext h t; exact ihc _ ((hρ.lift h).lift (X := .list _) t)
  | lam body ihb => simp only [subst, eval]; funext x; exact ihb _ (hρ.lift x)
  | app f u ihf ihu => simp only [subst, eval, ihf σ hρ, ihu σ hρ]
  | letIn e body ihe ihb => simp only [subst, eval, ihe σ hρ]; exact ihb _ (hρ.lift _)

theorem IRExpr.eval_letS {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) (ρ : EnvIR Γ) :
    (letS e b).eval ρ = b.eval (e.eval ρ, ρ) := by
  unfold letS; split
  · exact b.eval_subst _ ⟨fun
      | .here => rfl
      | .there _ => rfl⟩
  · rfl

/-! ### Simplification -/

theorem drop0_ok {Γ : List IRTy} {X : IRTy} (x : X.denote) (ρ : EnvIR Γ) :
    ∀ {B} (m : IRMem (X :: Γ) B) (m' : IRMem Γ B), IRPRen.drop0 m = some m' → EnvIR.get m' ρ = EnvIR.get m (x, ρ)
  | _, .here, _, h => nomatch h
  | _, .there _, _, h => by cases h; rfl

theorem isVar_one {Δ : List IRTy} {A B C : IRTy} (e : IRExpr (C :: B :: Δ) A) (h : e.isVar 1 = true) :
    ∃ hA : B = A, e = hA ▸ .var (.there .here) := by
  cases e with
  | var m =>
      cases m with
      | here => exact nomatch (h : (0 == 1) = true)
      | there m => cases m with
        | here => exact ⟨rfl, rfl⟩
        | there m => exact nomatch (h : (m.idx + 2 == 1) = true)
  | _ => cases h

theorem IRExpr.eval_eta1 {Γ : List IRTy} {A B : IRTy} {b : IRExpr (A :: Γ) B} {f : IRExpr Γ (.arr A B)}
    (h : b.eta1 = some f) (ρ : EnvIR Γ) (x : A.denote) : f.eval ρ x = b.eval (x, ρ) := by
  unfold eta1 at h
  split at h
  · rename_i A' m a
    split at h
    · rename_i hA _; subst hA
      split at h
      · rename_i ha
        obtain ⟨_, rfl⟩ := isVar_zero a ha
        obtain ⟨m', hm, rfl⟩ := optMap_some h
        exact congrFun (drop0_ok x ρ m m' hm) x
      · cases h
    · cases h
  · cases h

theorem IRExpr.eval_eta2 {Γ : List IRTy} {A B C : IRTy} {e : IRExpr (B :: A :: Γ) C}
    {f : IRExpr Γ (.arr A (.arr B C))} (h : e.eta2 = some f) (ρ : EnvIR Γ) (x : A.denote) (y : B.denote) :
    f.eval ρ x y = e.eval (y, x, ρ) := by
  unfold eta2 at h
  split at h
  · rename_i B' A' m a b
    split at h
    · rename_i h1 h2 _ _; subst h1; subst h2
      split at h
      · rename_i hab
        rw [Bool.and_eq_true] at hab
        obtain ⟨_, rfl⟩ := isVar_one a hab.1
        obtain ⟨_, rfl⟩ := isVar_zero b hab.2
        obtain ⟨m', hm, rfl⟩ := optMap_some h
        exact congrFun (congrFun (drop01_ok y x ρ m m' hm) x) y
      · cases h
    · cases h
  · cases h

theorem IRExpr.eval_eta {Γ : List IRTy} {A B : IRTy} (b : IRExpr (A :: Γ) B) (ρ : EnvIR Γ) :
    b.eta.eval ρ = fun x => b.eval (x, ρ) := by
  unfold eta
  split
  · rename_i b
    split
    · rename_i f hf; funext x y; exact eval_eta2 hf ρ x y
    · rfl
  · split
    · rename_i f hf; funext x; exact eval_eta1 hf ρ x
    · rfl

theorem IRExpr.eval_fstS {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) (ρ : EnvIR Γ) :
    p.fstS.eval ρ = (p.eval ρ).1 := by
  unfold fstS; split
  · split <;> rfl
  · rfl

theorem IRExpr.eval_sndS {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) (ρ : EnvIR Γ) :
    p.sndS.eval ρ = (p.eval ρ).2 := by
  unfold sndS; split
  · split <;> rfl
  · rfl

theorem IRExpr.eval_appS {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) (ρ : EnvIR Γ) :
    (appS f a).eval ρ = f.eval ρ (a.eval ρ) := by
  unfold appS; split
  · rename_i b hb; rw [lamBody?_some hb]; exact eval_letS a b ρ
  · rfl

theorem IRExpr.eval_app2S {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A)
    (a : IRExpr Γ B) (ρ : EnvIR Γ) : (app2S f e a).eval ρ = f.eval ρ (e.eval ρ) (a.eval ρ) := by
  unfold app2S; split
  · rename_i g hg; rw [lamBody?_some hg]; split
    · rename_i b hb; rw [lamBody?_some hb]; split
      · exact b.eval_subst _ ⟨fun
          | .here => rfl
          | .there .here => rfl
          | .there (.there _) => rfl⟩
      · rw [eval_appS, eval_letS]; rfl
    · rw [eval_appS, eval_letS]; rfl
  · rfl

theorem IRExpr.eval_back {Δ : List IRTy} {X Y : IRTy} {x : IRExpr (X :: Δ) Y} (h : sumS.back x = true)
    (hXY : X = Y) (a : X.denote) (ρ : EnvIR Δ) : x.eval (a, ρ) = hXY ▸ a := by
  subst hXY
  unfold sumS.back at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨_, rfl⟩ := isVar_zero x h; rfl
  · rw [Bool.and_eq_true] at h
    cases X <;> first | rfl | exact absurd h.1 Bool.false_ne_true

theorem IRExpr.eval_same_left {Γ : List IRTy} {A B : IRTy} {u : IRExpr (A :: Γ) (.sum A B)}
    (h : sumS.same u true = true) (a : A.denote) (ρ : EnvIR Γ) : u.eval (a, ρ) = Sum.inl a := by
  cases u with
  | inl x => exact congrArg Sum.inl (eval_back h rfl a ρ)
  | _ => cases h

theorem IRExpr.eval_same_right {Γ : List IRTy} {A B : IRTy} {v : IRExpr (B :: Γ) (.sum A B)}
    (h : sumS.same v false = true) (b : B.denote) (ρ : EnvIR Γ) : v.eval (b, ρ) = Sum.inr b := by
  cases v with
  | inr x => exact congrArg Sum.inr (eval_back h rfl b ρ)
  | _ => cases h

theorem IRExpr.eval_sumS {Γ : List IRTy} {A B C : IRTy} (u : IRExpr (A :: Γ) C) (v : IRExpr (B :: Γ) C)
    (s : IRExpr Γ (.sum A B)) (ρ : EnvIR Γ) : (sumS u v s).eval ρ = (IRExpr.sumCase u v s).eval ρ := by
  unfold sumS
  split
  · split
    · rename_i h1 h2 _ _; subst h1; subst h2
      split
      · rename_i huv
        rw [Bool.and_eq_true] at huv
        simp only [eval]
        cases s.eval ρ with
        | inl a => exact (eval_same_left huv.1 a ρ).symm
        | inr b => exact (eval_same_right huv.2 b ρ).symm
      · rfl
    · rfl
  · rfl

theorem IRExpr.eval_natS {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C)
    (n : IRExpr Γ .nat) (ρ : EnvIR Γ) : (natS z s n).eval ρ = (IRExpr.natCase z s n).eval ρ := by
  unfold natS
  split
  · rename_i h1 _; subst h1
    split
    · rename_i h
      unfold isNatBack at h
      split at h
      · obtain ⟨_, rfl⟩ := isVar_zero _ h
        simp only [eval]
        cases n.eval ρ <;> rfl
      · cases h
    · rfl
  · rfl

theorem IRExpr.eval_simp {Γ : List IRTy} {A : IRTy} :
    ∀ (e : IRExpr Γ A) (ρ : EnvIR Γ), e.simp.eval ρ = e.eval ρ
  | .var _, _ | .unitLit, _ | .bLit _, _ | .nLit _, _ | .nil, _ => rfl
  | .succ e, ρ => congrArg Nat.succ (eval_simp e ρ)
  | .natOp o a b, ρ => by simp only [simp, eval, eval_simp a ρ, eval_simp b ρ]
  | .ite c t e, ρ => by simp only [simp, eval, eval_simp c ρ, eval_simp t ρ, eval_simp e ρ]
  | .natCase z s n, ρ => by
      rw [simp, eval_natS]
      simp only [eval, eval_simp n ρ]
      cases n.eval ρ with
      | zero => exact eval_simp z ρ
      | succ k => exact eval_simp s (k, ρ)
  | .natFold z s n, ρ => by
      simp only [simp, eval, eval_simp z ρ, eval_simp n ρ]
      congr 1; funext k ih; exact eval_simp s (ih, k, ρ)
  | .natFoldFun z s n, ρ => by
      simp only [simp, eval, eval_simp z ρ, eval_simp n ρ]
      congr 1; funext k ih a; exact eval_simp s (a, ih, k, ρ)
  | .pair a b, ρ => by simp only [simp, eval, eval_simp a ρ, eval_simp b ρ]
  | .fst p, ρ => by simp only [simp, eval_fstS, eval, eval_simp p ρ]
  | .snd p, ρ => by simp only [simp, eval_sndS, eval, eval_simp p ρ]
  | .inl a, ρ => congrArg Sum.inl (eval_simp a ρ)
  | .inr b, ρ => congrArg Sum.inr (eval_simp b ρ)
  | .sumCase u v s, ρ => by
      rw [simp, eval_sumS]
      simp only [eval, eval_simp s ρ]
      cases s.eval ρ with
      | inl a => exact eval_simp u (a, ρ)
      | inr b => exact eval_simp v (b, ρ)
  | .cons h t, ρ => by simp only [simp, eval, eval_simp h ρ, eval_simp t ρ]
  | .listCase z c xs, ρ => by
      simp only [simp, eval, eval_simp xs ρ]
      cases xs.eval ρ with
      | nil => exact eval_simp z ρ
      | cons hd tl => exact eval_simp c (tl, hd, ρ)
  | .listFold z c xs, ρ => by
      simp only [simp, eval, eval_simp z ρ, eval_simp xs ρ]
      congr 1; funext hd tl ih; exact eval_simp c (ih, tl, hd, ρ)
  | .listFoldFun z c xs, ρ => by
      simp only [simp, eval, eval_simp z ρ, eval_simp xs ρ]
      congr 1; funext hd tl ih b; exact eval_simp c (b, ih, tl, hd, ρ)
  | .natFoldStop z s n, ρ => by
      simp only [simp, eval, eval_simp z ρ, eval_simp n ρ]
      congr 1; funext k; exact eval_simp s (k, ρ)
  | .listFoldStop z c xs, ρ => by
      simp only [simp, eval, eval_simp z ρ, eval_simp xs ρ]
      congr 1; funext hd tl; exact eval_simp c (tl, hd, ρ)
  | .lam body, ρ => by
      rw [simp, eval_eta]; funext x; exact eval_simp body (x, ρ)
  | .app f u, ρ => by
      have hu := eval_simp u ρ
      cases f with
      | app g e =>
          have hg := eval_simp g ρ; have he := eval_simp e ρ
          simp only [simp, eval_app2S, eval, hg, he, hu]
      | _ => exact (eval_appS _ _ ρ).trans (by rw [hu, eval_simp _ ρ]; rfl)
  | .letIn e body, ρ => by
      simp only [simp, eval_letS, eval, eval_simp e ρ]
      exact eval_simp body (e.eval ρ, ρ)

/-! ### Folds that pass their argument on -/

/-- `ρ` is the environment `ρ0` with `d` more variables. -/
inductive EnvIR.Above {Γ0 : List IRTy} (ρ0 : EnvIR Γ0) : (Γ : List IRTy) → EnvIR Γ → Nat → Prop
  | base : Above ρ0 Γ0 ρ0 0
  | more {Γ : List IRTy} {ρ : EnvIR Γ} {d : Nat} (X : IRTy) (x : X.denote) (h : Above ρ0 Γ ρ d) :
      Above ρ0 (X :: Γ) (x, ρ) (d + 1)

theorem EnvIR.Above.get {Γ0 : List IRTy} {ρ0 : EnvIR Γ0} {Γ : List IRTy} {ρ : EnvIR Γ} {d : Nat}
    (h : EnvIR.Above ρ0 Γ ρ d) {A : IRTy} (m : IRMem Γ A) {i : Nat} (hm : m.idx = d + i) :
    ∃ m0 : IRMem Γ0 A, m0.idx = i ∧ EnvIR.get m ρ = EnvIR.get m0 ρ0 := by
  induction h with
  | base => exact ⟨m, by rw [hm, Nat.zero_add], rfl⟩
  | more X x h ih =>
      cases m with
      | here => exact absurd hm (by simp only [IRMem.idx]; omega)
      | there m => exact ih m (by simp only [IRMem.idx] at hm; omega)

theorem isVar_above {Γ0 : List IRTy} {ρ0 : EnvIR Γ0} {Γ : List IRTy} {ρ : EnvIR Γ} {d : Nat}
    (h : EnvIR.Above ρ0 Γ ρ d) {A : IRTy} {e : IRExpr Γ A} {i : Nat} (he : e.isVar (d + i) = true) :
    ∃ m0 : IRMem Γ0 A, m0.idx = i ∧ e.eval ρ = EnvIR.get m0 ρ0 := by
  cases e with
  | var m => exact h.get m (Nat.eq_of_beq_eq_true he)
  | _ => cases he

/-- Where `hit` finds a recursive call, its value is `v`. -/
abbrev HitOk (hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool) {Γ0 : List IRTy} (ρ0 : EnvIR Γ0)
    {B : IRTy} (v : B.denote) : Prop :=
  ∀ {Γ : List IRTy} {ρ : EnvIR Γ} {d : Nat} (_ : EnvIR.Above ρ0 Γ ρ d) (e : IRExpr Γ B), hit d e = true →
    e.eval ρ = v

theorem isCall1_ok {Γ : List IRTy} {A B X : IRTy} (a : A.denote) (ih : A.denote → B.denote) (ρ : EnvIR (X :: Γ)) :
    HitOk IRExpr.isCall1 (Γ0 := A :: .arr A B :: X :: Γ) (a, ih, ρ) (ih a) := by
  intro Γ' ρ' d h e he
  cases e with
  | app f u =>
      replace he := (Bool.and_eq_true _ _).mp he
      obtain ⟨mf, hf, hfe⟩ := isVar_above h he.1
      obtain ⟨mu, hu, hue⟩ := isVar_above (i := 0) h he.2
      cases mf with
      | here => cases hf
      | there mf => cases mf with
        | there mf => cases hf
        | here => cases mu with
          | there mu => cases hu
          | here => simp only [IRExpr.eval, hfe, hue]; rfl
  | _ => cases he

theorem isCall2_ok {Γ : List IRTy} {A A2 B X : IRTy} (a : A.denote) (b : A2.denote)
    (ih : A.denote → A2.denote → B.denote) (ρ : EnvIR (X :: Γ)) :
    HitOk IRExpr.isCall2 (Γ0 := A2 :: A :: .arr A (.arr A2 B) :: X :: Γ) (b, a, ih, ρ) (ih a b) := by
  intro Γ' ρ' d h e he
  cases e with
  | app g u => cases g with
    | app f w =>
      replace he := (Bool.and_eq_true _ _).mp he
      rw [Bool.and_eq_true] at he
      obtain ⟨mf, hf, hfe⟩ := isVar_above h he.1.1
      obtain ⟨mw, hw, hwe⟩ := isVar_above h he.1.2
      obtain ⟨mu, hu, hue⟩ := isVar_above (i := 0) h he.2
      cases mf with
      | here => cases hf
      | there mf => cases mf with
        | here => cases hf
        | there mf => cases mf with
          | there mf => cases hf
          | here => cases mu with
            | there mu => cases hu
            | here => cases mw with
              | here => cases hw
              | there mw => cases mw with
                | there mw => cases hw
                | here => simp only [IRExpr.eval, hfe, hwe, hue]; rfl
    | _ => cases he
  | _ => cases he

/-- The variables that `r` keeps have the same values. -/
structure IRPRen.Ok {Δ Γ : List IRTy} (r : IRPRen Δ Γ) (ρΔ : EnvIR Δ) (ρΓ : EnvIR Γ) : Prop where
  get : ∀ {B : IRTy} (m : IRMem Γ B) (m' : IRMem Δ B), r m = some m' → EnvIR.get m' ρΔ = EnvIR.get m ρΓ

theorem IRPRen.Ok.lift {Δ Γ : List IRTy} {r : IRPRen Δ Γ} {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ} (h : IRPRen.Ok r ρΔ ρΓ)
    {X : IRTy} (x : X.denote) : IRPRen.Ok (IRPRen.lift (B := X) r) (x, ρΔ) (x, ρΓ) :=
  ⟨pr_lift_ok h.get x⟩

theorem IRExpr.eval_passOn {hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool} {Γ0 : List IRTy}
    {ρ0 : EnvIR Γ0} {B : IRTy} {v : B.denote} (hHit : HitOk hit ρ0 v) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} {r : IRPRen Δ Γ} {d : Nat} {q : IRMem Δ B} {e' : IRExpr Δ A} {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ},
      EnvIR.Above ρ0 Γ ρΓ d → IRPRen.Ok r ρΔ ρΓ → EnvIR.get q ρΔ = v → e.passOn hit r d q = some e' →
      e'.eval ρΔ = e.eval ρΓ := by
  induction e with
  | var _ | unitLit | bLit _ | nLit _ | nil | natFold _ _ _ | natFoldFun _ _ _ | listFold _ _ _ | listFoldFun _ _ _
  | natFoldStop _ _ _ | listFoldStop _ _ _ | lam _ =>
      intro Δ r d q e' ρΔ ρΓ _ hr _ h
      exact IRExpr.eval_prename r _ hr.get h
  | app f a ihf iha =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      unfold passOn at h
      split at h
      · rename_i hh
        split at h
        · rename_i hE _; subst hE
          cases h
          exact hq.trans (hHit hd _ hh).symm
        · cases h
      · obtain ⟨f', hf, h⟩ := optBind_some h
        obtain ⟨a', ha, rfl⟩ := optMap_some h
        simp only [eval, ihf hd hr hq hf, iha hd hr hq ha]
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨a', ha, rfl⟩ := optMap_some h
      simp only [eval, ih hd hr hq ha]
  | natOp o a b iha ihb =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨a', ha, h⟩ := optBind_some h
      obtain ⟨b', hb, rfl⟩ := optMap_some h
      simp only [eval, iha hd hr hq ha, ihb hd hr hq hb]
  | pair a b iha ihb | cons a b iha ihb =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨a', ha, h⟩ := optBind_some h
      obtain ⟨b', hb, rfl⟩ := optMap_some h
      simp only [eval, iha hd hr hq ha, ihb hd hr hq hb]
  | ite c t e ihc iht ihe =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨c', hc, h⟩ := optBind_some h
      obtain ⟨t', ht, h⟩ := optBind_some h
      obtain ⟨e', he, rfl⟩ := optMap_some h
      simp only [eval, ihc hd hr hq hc, iht hd hr hq ht, ihe hd hr hq he]
  | natCase z s n ihz ihs ihn =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨z', hz, h⟩ := optBind_some h
      obtain ⟨s', hs, h⟩ := optBind_some h
      obtain ⟨n', hn, rfl⟩ := optMap_some h
      simp only [eval, ihn hd hr hq hn]
      cases n.eval ρΓ with
      | zero => exact ihz hd hr hq hz
      | succ k => exact ihs (.more .nat k hd) (hr.lift (X := .nat) k) hq hs
  | sumCase u w s ihu ihw ihs =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨u', hu, h⟩ := optBind_some h
      obtain ⟨w', hw, h⟩ := optBind_some h
      obtain ⟨s', hs, rfl⟩ := optMap_some h
      simp only [eval, ihs hd hr hq hs]
      cases s.eval ρΓ with
      | inl a => exact ihu (.more _ a hd) (hr.lift a) hq hu
      | inr b => exact ihw (.more _ b hd) (hr.lift b) hq hw
  | listCase z c xs ihz ihc ihxs =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨z', hz, h⟩ := optBind_some h
      obtain ⟨c', hc, h⟩ := optBind_some h
      obtain ⟨xs', hxs, rfl⟩ := optMap_some h
      simp only [eval, ihxs hd hr hq hxs]
      cases xs.eval ρΓ with
      | nil => exact ihz hd hr hq hz
      | cons a t => exact ihc (.more (.list _) t (.more _ a hd)) ((hr.lift a).lift (X := .list _) t) hq hc
  | letIn e b ihe ihb =>
      intro Δ r d q e' ρΔ ρΓ hd hr hq h
      obtain ⟨a', ha, h⟩ := optBind_some h
      obtain ⟨b', hb, rfl⟩ := optMap_some h
      simp only [eval, ihe hd hr hq ha]
      exact ihb (.more _ _ hd) (hr.lift _) hq hb

theorem IRPRen.Ok.cons {Δ Γ : List IRTy} {r : IRPRen Δ Γ} {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ} (h : IRPRen.Ok r ρΔ ρΓ)
    {X : IRTy} {o : Option (IRMem Δ X)} {x : X.denote} (ho : ∀ m, o = some m → EnvIR.get m ρΔ = x) :
    IRPRen.Ok (IRPRen.cons o r) ρΔ (x, ρΓ) where
  get
    | .here, m', h' => ho m' h'
    | .there m, m', h' => h.get m m' h'

theorem passed_ok {Γ : List IRTy} {A B C : IRTy} (a : A.denote) (f : C.denote) (k : Nat) (b : B.denote)
    (ρ : EnvIR Γ) : IRPRen.Ok (IRPRen.passed (Γ := Γ) (A := A) (B := B) (C := C)) (b, k, a, ρ) (a, f, k, ρ) :=
  .cons (.cons (o := none) (.cons (X := .nat) (o := some _) ⟨fun _ _ h => by cases h; rfl⟩ fun _ h => by cases h; rfl)
    fun _ h => nomatch h)
    fun _ h => by cases h; rfl

theorem passed2_ok {Γ : List IRTy} {A A2 B C : IRTy} (a : A.denote) (a2 : A2.denote) (f : C.denote) (k : Nat)
    (b : B.denote) (ρ : EnvIR Γ) :
    IRPRen.Ok (IRPRen.passed2 (Γ := Γ) (A := A) (A2 := A2) (B := B) (C := C)) (b, k, a2, a, ρ) (a2, a, f, k, ρ) :=
  .cons (.cons (.cons (o := none) (.cons (X := .nat) (o := some _) ⟨fun _ _ h => by cases h; rfl⟩ fun _ h => by cases h; rfl)
    fun _ h => nomatch h) fun _ h => by cases h; rfl) fun _ h => by cases h; rfl

/-! ### Folds that wait for a number -/

theorem IRPRen.Ok.past {Δ Γ : List IRTy} {r : IRPRen Δ Γ} {ρΔ : EnvIR Δ} {ρΓ : EnvIR Γ} (h : IRPRen.Ok r ρΔ ρΓ)
    {X : IRTy} (x : X.denote) : IRPRen.Ok (IRPRen.past (X := X) r) ρΔ (x, ρΓ) :=
  h.cons fun _ h' => nomatch h'

/-- The variable of type `A` with index `i` has the value `v`. -/
structure VarIs {Γ : List IRTy} (ρ : EnvIR Γ) (i : Nat) {A : IRTy} (v : A.denote) : Prop where
  get : ∀ m : IRMem Γ A, m.idx = i → EnvIR.get m ρ = v

theorem VarIs.more {Γ : List IRTy} {ρ : EnvIR Γ} {i : Nat} {A : IRTy} {v : A.denote} (h : VarIs ρ i v)
    {X : IRTy} (x : X.denote) : VarIs (Γ := X :: Γ) (x, ρ) (i + 1) v where
  get := by
    intro m h'
    cases m with
    | here => cases h'
    | there m => exact h.get m (Nat.succ.inj h')

theorem IRExpr.eval_counter? {Γ : List IRTy} {k K : Nat} {ρ : EnvIR Γ} (hk : VarIs (A := .nat) ρ k K) :
    ∀ {A : IRTy} (e : IRExpr Γ A) (hA : A = .nat) {p : Nat}, e.counter? k = some p →
      (hA ▸ e : IRExpr Γ .nat).eval ρ = K + p := by
  intro A e
  induction e with
  | var c =>
      intro hA p h; subst hA
      unfold counter? at h
      split at h
      · rename_i hc; cases h; exact hk.get c hc
      · cases h
  | succ e ih =>
      intro hA p h
      unfold counter? at h
      split at h
      · rename_i q hq; cases h; exact congrArg Nat.succ (ih hk rfl hq)
      · cases h
  | _ => intro hA p h; cases h

theorem IRExpr.eval_subS {Γ : List IRTy} (e : IRExpr Γ .nat) (p : Nat) (ρ : EnvIR Γ) :
    (e.subS p).eval ρ = e.eval ρ - p := by
  unfold subS; split
  · rename_i h; rw [h]; rfl
  · rfl

private theorem max_le {a b K : Nat} (h : a + (b - a) ≤ K) : a ≤ K ∧ b ≤ K :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) h,
    Nat.le_trans (Nat.le_add_of_sub_le (Nat.le_refl _)) (Nat.add_comm _ _ ▸ h)⟩

theorem IRExpr.eval_maxS {Γ : List IRTy} (a b : IRExpr Γ .nat) (ρ : EnvIR Γ) {K : Nat}
    (h : (maxS a b).eval ρ ≤ K) : a.eval ρ ≤ K ∧ b.eval ρ ≤ K := by
  unfold maxS at h; split at h
  · exact ⟨Nat.zero_le _, h⟩
  · exact ⟨h, Nat.zero_le _⟩
  · exact max_le h

private theorem sub_pos_eq {a b : Nat} (h : b < a) : a - b = a - b - 1 + 1 := by omega

theorem IRExpr.eval_settled {Δ Γ : List IRTy} {k K : Nat} {r : IRPRen Δ Γ} {ρΔ : EnvIR Δ} {ρ : EnvIR Γ}
    (hk : VarIs (A := .nat) ρ k K) (hr : IRPRen.Ok r ρΔ ρ) (e : IRExpr Γ .nat) {m : IRExpr Δ .nat} {b : Bool}
    (h : e.settled k r = some (m, b)) (hm : m.eval ρΔ ≤ K) :
    if b then ∃ j, e.eval ρ = j + 1 else e.eval ρ = 0 := by
  unfold settled at h
  split at h
  · rename_i a b _
    split at h
    · rename_i p ha _
      have ha := eval_counter? hk a rfl ha
      split at h
      · rename_i b' hb
        have hb := eval_prename r b hr.get hb
        split at h
        · cases h
          have he : (IRExpr.natOp .sub a b).eval ρ = K + p - b'.eval ρΔ := by
            simp only [eval, ha, ← hb]; rfl
          refine ⟨K + p - b'.eval ρΔ - 1, he.trans ?_⟩
          split at hm
          · exact sub_pos_eq hm
          · rw [eval_subS] at hm; exact sub_pos_eq (Nat.lt_succ_of_le (Nat.le_add_of_sub_le hm))
        · cases h
      · cases h
    · rename_i p _ hb
      have hb := eval_counter? hk b rfl hb
      split at h
      · rename_i a' ha
        have ha := eval_prename r a hr.get ha
        split at h
        · cases h
          rw [eval_subS] at hm
          have he : (IRExpr.natOp .sub a b).eval ρ = a'.eval ρΔ - (K + p) := by
            simp only [eval, hb, ← ha]; rfl
          exact he.trans (Nat.sub_eq_zero_of_le (Nat.le_add_of_sub_le hm))
        · cases h
      · cases h
    · cases h
  · cases h

theorem IRExpr.eval_settles {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} {k K : Nat} {r : IRPRen Δ Γ} {ρΔ : EnvIR Δ} {ρ : EnvIR Γ} (_ : VarIs (A := .nat) ρ k K)
      (_ : IRPRen.Ok r ρΔ ρ) (hA : A = .bool) {m : IRExpr Δ .nat} {b : Bool} (_ : e.settles k r = some (m, b))
      (_ : m.eval ρΔ ≤ K), (hA ▸ e : IRExpr Γ .bool).eval ρ = b := by
  induction e with
  | bLit c => intro Δ k K r ρΔ ρ hk hr hA m b h hm; cases h; rfl
  | natCase z s c ihz ihs _ =>
      intro Δ k K r ρΔ ρ hk hr hA m b h hm
      subst hA
      unfold settles at h
      split at h
      · rename_i m1 hc
        split at h
        · rename_i m2 b' hs; cases h
          obtain ⟨h1, h2⟩ := eval_maxS _ _ _ hm
          obtain ⟨j, hj⟩ := eval_settled hk hr c hc h1
          simp only [eval, hj]
          exact ihs (hk.more (X := .nat) j) (hr.past (X := .nat) j) rfl hs h2
        · cases h
      · rename_i m1 hc
        split at h
        · rename_i m2 b' hz; cases h
          obtain ⟨h1, h2⟩ := eval_maxS _ _ _ hm
          have hj : c.eval ρ = 0 := eval_settled hk hr c hc h1
          simp only [eval, hj]
          exact ihz hk hr rfl hz h2
        · cases h
      · cases h
  | _ => intro Δ k K r ρΔ ρ hk hr hA m b h hm; cases h

theorem IRExpr.eval_waits {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} {k i K : Nat} {v : A.denote} {r : IRPRen Δ Γ} {ρΔ : EnvIR Δ} {ρ : EnvIR Γ}
      (_ : VarIs (A := .nat) ρ k K) (_ : VarIs ρ i v) (_ : IRPRen.Ok r ρΔ ρ) {m : IRExpr Δ .nat}
      (_ : e.waits k i r = some m) (_ : m.eval ρΔ ≤ K), e.eval ρ = v := by
  induction e with
  | var c =>
      intro Δ k i K v r ρΔ ρ hk hi hr m h hm
      unfold waits at h
      split at h
      · rename_i hc; exact hi.get c hc
      · cases h
  | natCase z s c ihz ihs _ =>
      intro Δ k i K v r ρΔ ρ hk hi hr m h hm
      unfold waits at h
      split at h
      · rename_i m1 hc
        obtain ⟨m2, hs, rfl⟩ := optMap_some h
        obtain ⟨h1, h2⟩ := eval_maxS _ _ _ hm
        obtain ⟨j, hj⟩ := eval_settled hk hr c hc h1
        simp only [eval, hj]
        exact ihs (hk.more (X := .nat) j) (hi.more (X := .nat) j) (hr.past (X := .nat) j) hs h2
      · rename_i m1 hc
        obtain ⟨m2, hz, rfl⟩ := optMap_some h
        obtain ⟨h1, h2⟩ := eval_maxS _ _ _ hm
        have hj : c.eval ρ = 0 := eval_settled hk hr c hc h1
        simp only [eval, hj]
        exact ihz hk hi hr hz h2
      · cases h
  | ite c t e _ iht ihe =>
      intro Δ k i K v r ρΔ ρ hk hi hr m h hm
      unfold waits at h
      split at h
      · rename_i m1 hc
        obtain ⟨m2, ht, rfl⟩ := optMap_some h
        obtain ⟨h1, h2⟩ := eval_maxS _ _ _ hm
        have hj : c.eval ρ = true := eval_settles c hk hr rfl hc h1
        simp only [eval, hj, ↓reduceIte]
        exact iht hk hi hr ht h2
      · rename_i m1 hc
        obtain ⟨m2, he, rfl⟩ := optMap_some h
        obtain ⟨h1, h2⟩ := eval_maxS _ _ _ hm
        have hj : c.eval ρ = false := eval_settles c hk hr rfl hc h1
        simp only [eval, hj, Bool.false_eq_true, ↓reduceIte]
        exact ihe hk hi hr he h2
      · cases h
  | _ => intro Δ k i K v r ρΔ ρ hk hi hr m h hm; cases h

theorem natFoldHost_from {α : Type} (z : α) (s : Nat → α → α) (m : Nat) (h : ∀ k a, m ≤ k → s k a = a) :
    ∀ n, natFoldHost z s (n - (n - m)) = natFoldHost z s n
  | 0 => by rw [Nat.zero_sub]
  | n + 1 => by
      by_cases hn : m ≤ n
      · have h1 : n + 1 - (n + 1 - m) = n - (n - m) := by omega
        rw [h1, natFoldHost_from z s m h n, natFoldHost_succ, h n _ hn]
      · have h1 : n + 1 - (n + 1 - m) = n + 1 := by omega
        rw [h1]

theorem IRExpr.eval_foldFrom {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A) (s : IRExpr (A :: .nat :: Γ) A)
    (n : IRExpr Γ .nat) (ρ : EnvIR Γ) : (foldFrom z s n).eval ρ = (IRExpr.natFold z s n).eval ρ := by
  have hw : ∀ {m}, s.waits 1 0 IRPRen.drop01 = some m → ∀ (k : Nat) (a : A.denote), m.eval ρ ≤ k →
      s.eval (a, k, ρ) = a := fun hm k a hk =>
    eval_waits s (k := 1) (i := 0) (K := k) (ρ := (a, k, ρ))
      ⟨by
        intro x hx
        cases x with
        | here => cases hx
        | there x => cases x with
          | here => rfl
          | there x => cases hx⟩
      ⟨by
        intro x hx
        cases x with
        | here => rfl
        | there x => cases hx⟩
      ⟨drop01_ok (Y := .nat) a k ρ⟩ hm hk
  unfold foldFrom
  split
  · rename_i hm
    have h := natFoldHost_from (z.eval ρ) (fun k a => s.eval (a, k, ρ)) 0 (hw hm) (n.eval ρ)
    rw [Nat.sub_zero, Nat.sub_self] at h
    exact h
  · rename_i m _ hm
    split
    · rfl
    · have hs : ∀ (x : Nat) (k : Nat) (a : A.denote),
          (s.rename (IRRen.lift (IRRen.lift (fun {_} m => .there (B := .nat) m)))).eval (a, k, x, ρ) =
            s.eval (a, k, ρ) := fun x k a =>
        s.eval_rename _ fun
          | .here => rfl
          | .there .here => rfl
          | .there (.there _) => rfl
      simp only [eval, hs]
      rw [eval_weaken1 z, eval_weaken1 m]
      exact natFoldHost_from _ _ _ (hw hm) _
  · rfl

/-- A fold to functions that passes its argument on is a fold for each argument. -/
theorem natFoldFunHost_pass {α β : Type} (z : α → β) (s : Nat → (α → β) → α → β) (s' : Nat → β → β) (a : α)
    (h : ∀ k (ih : α → β), s' k (ih a) = s k ih a) : ∀ n, natFoldFunHost z s n a = natFoldHost (z a) s' n := by
  intro n
  rw [natFoldFunHost_eq]
  induction n with
  | zero => rfl
  | succ k ih => rw [natFoldHost_succ, natFoldHost_succ, ← ih]; exact (h k _).symm

theorem IRExpr.eval_foldPass1 {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (foldPass1 z s n).eval ρ = (IRExpr.natFoldFun z s n).eval ρ := by
  unfold foldPass1
  split
  · rfl
  · rename_i s' hs
    split
    · rw [eval_letS, eval_letS, eval_weaken1 z]
      have hr : ∀ (x : Nat) (f : A.denote → B.denote) (a : A.denote) (k : Nat) (b : B.denote),
          (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))).eval
            (b, k, a, f, x, ρ) = s'.eval (b, k, a, ρ) := fun x f a k b =>
        s'.eval_rename _ fun
          | .here | .there .here | .there (.there .here) | .there (.there (.there _)) => rfl
      simp only [eval]
      funext a
      rw [eval_foldFrom]
      simp only [eval, EnvIR.get, hr]
      refine (natFoldFunHost_pass _ _ _ a (fun k ih => ?_) _).symm
      exact eval_passOn (isCall1_ok (X := .nat) a ih (k, ρ)) s .base (passed_ok (C := .arr _ _) a ih k (ih a) ρ) rfl hs
    · rfl

theorem IRExpr.eval_foldPass {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (foldPass z s n).eval ρ = (IRExpr.natFoldFun z s n).eval ρ := by
  cases B with
  | arr A2 B =>
    unfold foldPass
    dsimp only
    split
    · exact eval_foldPass1 z s n ρ
    · rename_i b hb
      split
      · exact eval_foldPass1 z s n ρ
      · rename_i s' hs
        split
        · have hb := lamBody?_some hb
          subst hb
          rw [eval_letS, eval_letS, eval_weaken1 z]
          have hr : ∀ (x : Nat) (f : A.denote → A2.denote → B.denote) (a : A.denote) (a2 : A2.denote) (k : Nat) (b : B.denote),
              (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift fun {_} m =>
                .there (B := .arr A (.arr A2 B)) (.there (B := .nat) m)))))).eval (b, k, a2, a, f, x, ρ) =
                  s'.eval (b, k, a2, a, ρ) := fun x f a a2 k b =>
            s'.eval_rename _ fun
              | .here | .there .here | .there (.there .here) | .there (.there (.there .here))
              | .there (.there (.there (.there _))) => rfl
          simp only [eval]
          funext a a2
          rw [eval_foldFrom]
          simp only [eval, EnvIR.get, hr]
          rw [natFoldFunHost_eq]
          have h : ∀ m, natFoldHost (z.eval ρ) (fun k ih a => (fun x => b.eval (x, a, ih, k, ρ))) m a a2 =
              natFoldHost (z.eval ρ a a2) (fun k ih => s'.eval (ih, k, a2, a, ρ)) m := by
            intro m
            induction m with
            | zero => rfl
            | succ k ih =>
                rw [natFoldHost_succ, natFoldHost_succ, ← ih]
                exact (eval_passOn (isCall2_ok (X := .nat) a a2 _ (k, ρ)) b .base
                  (passed2_ok (C := .arr _ (.arr _ _)) a a2 _ k _ ρ) rfl hs).symm
          exact (h _).symm
        · exact eval_foldPass1 z s n ρ
  | _ => exact eval_foldPass1 z s n ρ

theorem IRExpr.eval_optIndex {Γ : List IRTy} {A : IRTy} :
    ∀ (e : IRExpr Γ A) (ρ : EnvIR Γ), e.optIndex.eval ρ = e.eval ρ
  | .var _, _ | .unitLit, _ | .bLit _, _ | .nLit _, _ | .nil, _ => rfl
  | .succ e, ρ => congrArg Nat.succ (eval_optIndex e ρ)
  | .natOp o a b, ρ => by simp only [optIndex, eval, eval_optIndex a ρ, eval_optIndex b ρ]
  | .ite c t e, ρ => by simp only [optIndex, eval, eval_optIndex c ρ, eval_optIndex t ρ, eval_optIndex e ρ]
  | .natCase z s n, ρ => by
      simp only [optIndex, eval, eval_optIndex n ρ]
      cases n.eval ρ with
      | zero => exact eval_optIndex z ρ
      | succ k => exact eval_optIndex s (k, ρ)
  | .natFold z s n, ρ => by
      rw [optIndex, eval_foldFrom]
      simp only [eval, eval_optIndex z ρ, eval_optIndex n ρ]
      congr 1; funext k ih; exact eval_optIndex s (ih, k, ρ)
  | .natFoldFun z s n, ρ => by
      rw [optIndex, eval_foldPass]
      simp only [eval, eval_optIndex z ρ, eval_optIndex n ρ]
      congr 1; funext k ih a; exact eval_optIndex s (a, ih, k, ρ)
  | .pair a b, ρ => by simp only [optIndex, eval, eval_optIndex a ρ, eval_optIndex b ρ]
  | .fst p, ρ => by simp only [optIndex, eval, eval_optIndex p ρ]
  | .snd p, ρ => by simp only [optIndex, eval, eval_optIndex p ρ]
  | .inl a, ρ => congrArg Sum.inl (eval_optIndex a ρ)
  | .inr b, ρ => congrArg Sum.inr (eval_optIndex b ρ)
  | .sumCase u v s, ρ => by
      simp only [optIndex, eval, eval_optIndex s ρ]
      cases s.eval ρ with
      | inl a => exact eval_optIndex u (a, ρ)
      | inr b => exact eval_optIndex v (b, ρ)
  | .cons h t, ρ => by simp only [optIndex, eval, eval_optIndex h ρ, eval_optIndex t ρ]
  | .listCase z c xs, ρ => by
      simp only [optIndex, eval, eval_optIndex xs ρ]
      cases xs.eval ρ with
      | nil => exact eval_optIndex z ρ
      | cons hd tl => exact eval_optIndex c (tl, hd, ρ)
  | .listFold z c xs, ρ => by
      simp only [optIndex, eval, eval_optIndex z ρ, eval_optIndex xs ρ]
      congr 1; funext hd tl ih; exact eval_optIndex c (ih, tl, hd, ρ)
  | .listFoldFun z c xs, ρ => by
      simp only [optIndex, eval, eval_optIndex z ρ, eval_optIndex xs ρ]
      congr 1; funext hd tl ih b; exact eval_optIndex c (b, ih, tl, hd, ρ)
  | .natFoldStop z s n, ρ => by
      simp only [optIndex, eval, eval_optIndex z ρ, eval_optIndex n ρ]
      congr 1; funext k; exact eval_optIndex s (k, ρ)
  | .listFoldStop z c xs, ρ => by
      simp only [optIndex, eval, eval_optIndex z ρ, eval_optIndex xs ρ]
      congr 1; funext hd tl; exact eval_optIndex c (tl, hd, ρ)
  | .lam body, ρ => by
      simp only [optIndex, eval]; funext x; exact eval_optIndex body (x, ρ)
  | .app f u, ρ => by simp only [optIndex, eval, eval_optIndex f ρ, eval_optIndex u ρ]
  | .letIn e body, ρ => by
      simp only [optIndex, eval, eval_optIndex e ρ]
      exact eval_optIndex body (e.eval ρ, ρ)

end Feijoa.Extract
