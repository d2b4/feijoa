import CountSteps
/-! The two halves of the tie between a count and its program that can be proved without the kernel.

`IRExpr.count` writes the count of a `CoreIR` program as another `CoreIR` program.
- `eval_count`: that program computes exactly `IRExpr.steps`.
- `steps_same`: the value that `IRExpr.steps` returns beside the count is the program's own. -/
namespace Feijoa.Extract

/-! ## The counted program -/

section
variable {Γ : List IRTy} {A B C D E : IRTy}
abbrev v0 : IRExpr (A :: Γ) A := .var .here
abbrev v1 : IRExpr (B :: A :: Γ) A := .var (.there .here)
abbrev v2 : IRExpr (C :: B :: A :: Γ) A := .var (.there (.there .here))
abbrev plus (a b : IRExpr Γ .nat) : IRExpr Γ .nat := .natOp .add a b
/-- `v1` and `v0` are two counted values. Their steps and one more, with the value `v`. -/
abbrev both (v : IRExpr (.pair .nat B :: .pair .nat A :: Γ) C) :
    IRExpr (.pair .nat B :: .pair .nat A :: Γ) (.pair .nat C) :=
  .pair (.succ (plus (.fst v1) (.fst v0))) v

/-- Rename under one binder, two or three, past one or two new ones. -/
def past1 : IRRen (A :: B :: Γ) (A :: Γ) := IRRen.lift (fun m => .there m)
def past1' : IRRen (A :: B :: C :: Γ) (A :: B :: Γ) := IRRen.lift (IRRen.lift (fun m => .there m))
def pastFold : IRRen (A :: C :: B :: D :: E :: Γ) (A :: B :: Γ)
  | _, .here => .here
  | _, .there .here => .there (.there .here)
  | _, .there (.there m) => .there (.there (.there (.there (.there m))))
def pastFoldFun {F : IRTy} : IRRen (A :: B :: C :: D :: F :: Γ) (A :: B :: C :: Γ) :=
  IRRen.lift (IRRen.lift (IRRen.lift (fun m => .there (.there m))))
def pastListFold {F : IRTy} : IRRen (A :: F :: B :: C :: D :: E :: Γ) (A :: B :: C :: Γ)
  | _, .here => .here
  | _, .there .here => .there (.there .here)
  | _, .there (.there .here) => .there (.there (.there .here))
  | _, .there (.there (.there m)) => .there (.there (.there (.there (.there (.there m)))))
end

/-- The program that returns the steps of `e` with its value. -/
def IRExpr.count {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr (countedCtx Γ) (.pair .nat A.counted)
  | .var m => .pair (.nLit 1) (.var m.counted)
  | .unitLit => .pair (.nLit 1) .unitLit
  | .bLit b => .pair (.nLit 1) (.bLit b)
  | .nLit n => .pair (.nLit 1) (.nLit n)
  | .succ e => .letIn e.count (.pair (.succ (.fst v0)) (.succ (.snd v0)))
  | .natOp o a b => .letIn a.count (.letIn b.count.weaken1 (both (.natOp o (.snd v1) (.snd v0))))
  | .ite c t e => .letIn c.count (.letIn (.ite (.snd v0) t.count.weaken1 e.count.weaken1) (both (.snd v0)))
  | .natCase z s n =>
      .letIn n.count (.letIn (.natCase z.count.weaken1 (s.count.rename past1) (.snd v0)) (both (.snd v0)))
  | .natFold z s n =>
      .letIn z.count (.letIn n.count.weaken1 (.natFold (both (.snd v1))
        (.letIn (.snd v0) (.letIn (s.count.rename pastFold) (.pair (.succ (plus (.fst v2) (.fst v0))) (.snd v0))))
        (.snd v0)))
  | .natFoldFun z s n =>
      .letIn z.count (.letIn n.count.weaken1 (both (.natFoldFun (.snd v1)
        (.letIn (s.count.rename pastFoldFun) (.pair (.succ (.fst v0)) (.snd v0))) (.snd v0))))
  | .pair a b => .letIn a.count (.letIn b.count.weaken1 (both (.pair (.snd v1) (.snd v0))))
  | .fst p => .letIn p.count (.pair (.succ (.fst v0)) (.fst (.snd v0)))
  | .snd p => .letIn p.count (.pair (.succ (.fst v0)) (.snd (.snd v0)))
  | .inl a => .letIn a.count (.pair (.succ (.fst v0)) (.inl (.snd v0)))
  | .inr b => .letIn b.count (.pair (.succ (.fst v0)) (.inr (.snd v0)))
  | .sumCase u v s =>
      .letIn s.count (.letIn (.sumCase (u.count.rename past1) (v.count.rename past1) (.snd v0)) (both (.snd v0)))
  | .nil => .pair (.nLit 1) .nil
  | .cons h t => .letIn h.count (.letIn t.count.weaken1 (both (.cons (.snd v1) (.snd v0))))
  | .listCase z c xs =>
      .letIn xs.count (.letIn (.listCase z.count.weaken1 (c.count.rename past1') (.snd v0)) (both (.snd v0)))
  | .listFold z c xs =>
      .letIn z.count (.letIn xs.count.weaken1 (.listFold (both (.snd v1))
        (.letIn (.snd v0) (.letIn (c.count.rename pastListFold)
          (.pair (.succ (plus (.fst v2) (.fst v0))) (.snd v0))))
        (.snd v0)))
  | .lam body => .pair (.nLit 1) (.lam body.count)
  | .app f u =>
      .letIn f.count (.letIn u.count.weaken1 (.letIn (.app (.snd v1) (.snd v0))
        (.pair (.succ (plus (plus (.fst v2) (.fst v1)) (.fst v0))) (.snd v0))))
  | .letIn e body => .letIn e.count (.letIn (.letIn (.snd v0) (body.count.rename past1)) (both (.snd v0)))

/-! ## It computes the count -/

theorem natFoldC_eq {α : Type} (s : Nat → α → Nat × α) : ∀ (r k c : Nat) (a : α),
    natFoldC s r k c a = natFoldLoop (fun k p => (Nat.succ (p.1 + (s k p.2).1), (s k p.2).2)) r k (c, a)
  | 0, _, _, _ => rfl
  | r + 1, k, c, a => natFoldC_eq s r (k + 1) (c + (s k a).1 + 1) (s k a).2

theorem listFoldC_eq {α β : Type} (f : α → List α → β → Nat × β) : ∀ (l : List (α × List α)) (c : Nat) (a : β),
    listFoldC f l c a =
      listFoldLoop (fun h t p => (Nat.succ (p.1 + (f h t p.2).1), (f h t p.2).2)) l (c, a)
  | [], _, _ => rfl
  | (h, t) :: l, c, a => listFoldC_eq f l (c + (f h t a).1 + 1) (f h t a).2

theorem natFoldFunC_eq {α β : Type} (z : α → Nat × β) (s : Nat → (α → Nat × β) → α → Nat × β) : ∀ n,
    natFoldFunC z s n = natFoldFunHost z (fun k ih a => (Nat.succ (s k ih a).1, (s k ih a).2)) n
  | 0 => rfl
  | k + 1 => by
      funext a
      show (Nat.succ (s k (natFoldFunC z s k) a).1, (s k (natFoldFunC z s k) a).2) = _
      rw [natFoldFunC_eq z s k]; rfl

theorem get_past1 {Γ : List IRTy} {A B C : IRTy} (m : IRMem (A :: Γ) C) (a : A.denote) (b : B.denote)
    (ρ : EnvIR Γ) : EnvIR.get (past1 (B := B) m) (a, b, ρ) = EnvIR.get m (a, ρ) := by
  cases m <;> rfl

theorem get_past1' {Γ : List IRTy} {A B C D : IRTy} (m : IRMem (A :: B :: Γ) D) (a : A.denote) (b : B.denote)
    (c : C.denote) (ρ : EnvIR Γ) : EnvIR.get (past1' (C := C) m) (a, b, c, ρ) = EnvIR.get m (a, b, ρ) := by
  cases m with | here => rfl | there m => cases m <;> rfl

theorem get_pastFold {Γ : List IRTy} {A B C D E F : IRTy} (m : IRMem (A :: B :: Γ) F) (a : A.denote)
    (c : C.denote) (b : B.denote) (d : D.denote) (e : E.denote) (ρ : EnvIR Γ) :
    EnvIR.get (pastFold m) (a, c, b, d, e, ρ) = EnvIR.get m (a, b, ρ) := by
  cases m with | here => rfl | there m => cases m <;> rfl

theorem get_pastListFold {Γ : List IRTy} {A B C D E F G : IRTy} (m : IRMem (A :: B :: C :: Γ) G) (a : A.denote)
    (f : F.denote) (b : B.denote) (c : C.denote) (d : D.denote) (e : E.denote) (ρ : EnvIR Γ) :
    EnvIR.get (pastListFold m) (a, f, b, c, d, e, ρ) = EnvIR.get m (a, b, c, ρ) := by
  cases m with | here => rfl | there m => cases m with | here => rfl | there m => cases m <;> rfl

theorem get_pastFoldFun {Γ : List IRTy} {A B C D E F : IRTy} (m : IRMem (A :: B :: C :: Γ) F) (a : A.denote)
    (b : B.denote) (c : C.denote) (d : D.denote) (e : E.denote) (ρ : EnvIR Γ) :
    EnvIR.get (pastFoldFun m) (a, b, c, d, e, ρ) = EnvIR.get m (a, b, c, ρ) := by
  cases m with | here => rfl | there m => cases m with | here => rfl | there m => cases m <;> rfl

theorem IRExpr.eval_past {Δ Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} {f : EnvIR Γ → A.denote}
    (ih : ∀ ρ, e.eval ρ = f ρ) (r : IRRen Δ Γ) (ρΔ : EnvIR Δ) (ρΓ : EnvIR Γ)
    (h : ∀ {B} (m : IRMem Γ B), EnvIR.get (r m) ρΔ = EnvIR.get m ρΓ) : (e.rename r).eval ρΔ = f ρΓ :=
  (e.eval_rename r h).trans (ih ρΓ)

theorem IRExpr.eval_past0 {Γ : List IRTy} {A B : IRTy} {e : IRExpr Γ A} {f : EnvIR Γ → A.denote}
    (ih : ∀ ρ, e.eval ρ = f ρ) (b : B.denote) (ρ : EnvIR Γ) : (e.weaken1 (B := B)).eval (b, ρ) = f ρ :=
  (e.eval_weaken1 b ρ).trans (ih ρ)

/-- One more than the steps of two parts, with the value of the second. -/
abbrev after {α : Type} (c : Nat) (p : Nat × α) : Nat × α := (Nat.succ (c + p.1), p.2)

theorem IRExpr.eval_count {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (ρ : EnvC Γ) :
    e.count.eval ρ = e.steps ρ := by
  induction e with
  | var _ | unitLit | bLit _ | nLit _ | nil => rfl
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih => simp only [count, eval, steps, ih]; rfl
  | natOp o a b iha ihb | pair a b iha ihb | cons a b iha ihb =>
      simp only [count, eval, steps]; rw [eval_past0 ihb, iha]; rfl
  | ite c t e ihc iht ihe =>
      simp only [count, eval, steps]; rw [eval_past0 iht, eval_past0 ihe, ihc]; rfl
  | natCase z s n ihz ihs ihn =>
      simp only [count, eval, steps]; rw [ihn, eval_past0 ihz]
      generalize n.steps ρ = p
      obtain ⟨c, _ | k⟩ := p
      · rfl
      · exact congrArg (after c) (eval_past ihs (past1 (B := .pair .nat .nat)) (k, _, ρ) (k, ρ) fun m => get_past1 m _ _ _)
  | @sumCase Γ A B _ u v s ihu ihv ihs =>
      simp only [count, eval, steps]; rw [ihs]
      generalize s.steps ρ = p
      obtain ⟨c, a | b⟩ := p
      · exact congrArg (after c) (eval_past ihu (past1 (B := .pair .nat (.sum A.counted B.counted))) (a, _, ρ) (a, ρ) fun m => get_past1 m _ _ _)
      · exact congrArg (after c) (eval_past ihv (past1 (B := .pair .nat (.sum A.counted B.counted))) (b, _, ρ) (b, ρ) fun m => get_past1 m _ _ _)
  | @listCase Γ A _ z c xs ihz ihc ihxs =>
      simp only [count, eval, steps]; rw [ihxs, eval_past0 ihz]
      generalize xs.steps ρ = p
      obtain ⟨n, _ | ⟨a, t⟩⟩ := p
      · rfl
      · exact congrArg (after n) (eval_past ihc (past1' (C := .pair .nat (.list A.counted))) (t, a, _, ρ) (t, a, ρ) fun m => get_past1' m _ _ _ _)
  | @natFold Γ A z s n ihz ihs ihn =>
      simp only [count, eval, steps]; rw [eval_past0 ihn, ihz]
      refine Eq.trans (congrArg (fun F => natFoldLoop F _ _ _) (funext fun k => funext fun p => ?_))
        (natFoldC_eq _ _ _ _ _).symm
      exact congrArg (after p.1)
        (eval_past ihs (pastFold (C := .pair .nat A.counted) (D := .pair .nat .nat) (E := .pair .nat A.counted))
          (p.2, p, k, _, _, ρ) (p.2, k, ρ) fun m => get_pastFold m _ _ _ _ _ _)
  | @listFold Γ A B z c xs ihz ihc ihxs =>
      simp only [count, eval, steps]; rw [eval_past0 ihxs, ihz]
      refine Eq.trans (congrArg (fun F => listFoldLoop F _ _)
        (funext fun a => funext fun t => funext fun p => ?_)) (listFoldC_eq _ _ _ _).symm
      exact congrArg (after p.1)
        (eval_past ihc (pastListFold (F := .pair .nat B.counted) (D := .pair .nat (.list A.counted))
          (E := .pair .nat B.counted)) (p.2, p, t, a, _, _, ρ) (p.2, t, a, ρ) fun m => get_pastListFold m _ _ _ _ _ _ _)
  | @natFoldFun Γ A B z s n ihz ihs ihn =>
      simp only [count, eval, steps]; rw [eval_past0 ihn, ihz]
      refine congrArg (Prod.mk _) (Eq.trans (congrArg (fun F => natFoldFunHost _ F _)
        (funext fun k => funext fun g => funext fun a => ?_)) (natFoldFunC_eq _ _ _).symm)
      exact congrArg (fun r => (Nat.succ r.1, r.2))
        (eval_past ihs (pastFoldFun (D := .pair .nat .nat) (F := .pair .nat (.arr A.counted (.pair .nat B.counted))))
          (a, g, k, _, _, ρ) (a, g, k, ρ) fun m => get_pastFoldFun m _ _ _ _ _ _)
  | lam body ih => simp only [count, eval, steps, ih]
  | app f u ihf ihu => simp only [count, eval, steps]; rw [eval_past0 ihu, ihf]; rfl
  | @letIn Γ A _ e body ihe ihb =>
      simp only [count, eval, steps]; rw [ihe]
      exact congrArg (after _) (eval_past ihb (past1 (B := .pair .nat A.counted)) (_, _, ρ) (_, ρ) fun m => get_past1 m _ _ _)

/-! ## The value is the program's -/

/-- A value of the program and one of the counted program are the same: equal data, and functions that take
    the same arguments to the same results. -/
def SameList {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: m => R a b ∧ SameList R l m
  | _, _ => False

def Same : (A : IRTy) → A.denote → A.stepsDenote → Prop
  | .unit, _, _ => True
  | .bool, a, b => a = b
  | .nat, a, b => a = b
  | .pair A B, a, b => Same A a.1 b.1 ∧ Same B a.2 b.2
  | .sum A _, .inl a, .inl b => Same A a b
  | .sum _ B, .inr a, .inr b => Same B a b
  | .sum _ _, _, _ => False
  | .list A, l, m => SameList (Same A) l m
  | .arr A B, f, g => ∀ x y, Same A x y → Same B (f x) (g y).2

def SameEnv : (Γ : List IRTy) → EnvIR Γ → EnvC Γ → Prop
  | [], _, _ => True
  | A :: Γ, (a, ρ), (b, σ) => Same A a b ∧ SameEnv Γ ρ σ

theorem SameEnv.get : ∀ {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) {ρ : EnvIR Γ} {σ : EnvC Γ},
    SameEnv Γ ρ σ → Same A (EnvIR.get m ρ) (EnvC.get m σ)
  | _, _, .here, (_, _), (_, _), h => h.1
  | _, _, .there m, (_, _), (_, _), h => SameEnv.get m h.2

theorem natFold_same {A : IRTy} {s : Nat → A.denote → A.denote} {t : Nat → A.stepsDenote → Nat × A.stepsDenote}
    (h : ∀ k a b, Same A a b → Same A (s k a) (t k b).2) : ∀ (r k c : Nat) a b,
    Same A a b → Same A (natFoldLoop s r k a) (natFoldC t r k c b).2
  | 0, _, _, _, _, hab => hab
  | r + 1, k, _, a, b, hab => natFold_same h r (k + 1) _ _ _ (h k a b hab)

theorem listFold_same {A B : IRTy} {f : A.denote → List A.denote → B.denote → B.denote}
    {g : A.stepsDenote → List A.stepsDenote → B.stepsDenote → Nat × B.stepsDenote}
    (h : ∀ a b l m x y, Same A a b → SameList (Same A) l m → Same B x y → Same B (f a l x) (g b m y).2) :
    ∀ l m, SameList (Same A) l m → ∀ l' m' x y,
      (∀ x y c, Same B x y → Same B (listFoldLoop f l' x) (listFoldC g m' c y).2) → ∀ c, Same B x y →
      Same B (listFoldLoop f (revSuffixes l l') x) (listFoldC g (revSuffixes m m') c y).2
  | [], [], _, _, _, x, y, hk, c, hxy => hk x y c hxy
  | a :: l, b :: m, hl, l', m', x, y, hk, c, hxy =>
      listFold_same h l m hl.2 ((a, l) :: l') ((b, m) :: m') x y
        (fun x y _ hxy => hk _ _ _ (h a b l m x y hl.1 hl.2 hxy)) c hxy
  | [], _ :: _, hl, _, _, _, _, _, _, _ => hl.elim
  | _ :: _, [], hl, _, _, _, _, _, _, _ => hl.elim

theorem natFoldFun_same {A B : IRTy} {z : A.denote → B.denote} {z' : A.stepsDenote → Nat × B.stepsDenote}
    {s : Nat → (A.denote → B.denote) → A.denote → B.denote}
    {t : Nat → (A.stepsDenote → Nat × B.stepsDenote) → A.stepsDenote → Nat × B.stepsDenote}
    (hz : Same (.arr A B) z z') (h : ∀ k f g, Same (.arr A B) f g → Same (.arr A B) (s k f) (t k g)) :
    ∀ n, Same (.arr A B) (natFoldFunHost z s n) (natFoldFunC z' t n)
  | 0 => hz
  | k + 1 => fun x y hxy => h k _ _ (natFoldFun_same hz h k) x y hxy

theorem IRExpr.steps_same {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) {ρ : EnvIR Γ} {σ : EnvC Γ}
    (h : SameEnv Γ ρ σ) : Same A (e.eval ρ) (e.steps σ).2 := by
  induction e with
  | var m => exact h.get m
  | unitLit | nil => trivial
  | bLit _ | nLit _ => rfl
  | succ e ih => exact congrArg Nat.succ (ih h)
  | natOp o a b iha ihb =>
      show o.eval _ _ = o.eval _ _
      rw [show _ = _ from iha h, show _ = _ from ihb h]
  | ite c t e ihc iht ihe =>
      have hc : c.eval ρ = (c.steps σ).2 := ihc h
      simp only [eval, steps, hc]
      split
      · exact iht h
      · exact ihe h
  | natCase z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.steps σ).2 := ihn h
      simp only [eval, steps, hn]
      generalize n.steps σ = p
      obtain ⟨c, _ | k⟩ := p
      · exact ihz h
      · exact ihs ⟨rfl, h⟩
  | natFold z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.steps σ).2 := ihn h
      simp only [eval, steps, hn]
      exact natFold_same (fun k a b hab => ihs (ρ := (a, k, ρ)) (σ := (b, k, σ)) ⟨hab, rfl, h⟩) _ _ _ _ _ (ihz h)
  | natFoldFun z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.steps σ).2 := ihn h
      simp only [eval, steps, hn]
      exact natFoldFun_same (ihz h) (fun k f g hfg x y hxy => ihs (ρ := (x, f, k, ρ)) (σ := (y, g, k, σ))
        ⟨hxy, hfg, rfl, h⟩) _
  | pair a b iha ihb | cons a b iha ihb => exact ⟨iha h, ihb h⟩
  | fst p ih => exact (ih h).1
  | snd p ih => exact (ih h).2
  | inl a ih | inr a ih => exact ih h
  | sumCase u v s ihu ihv ihs =>
      have hs := ihs h
      simp only [eval, steps]
      generalize s.eval ρ = a at hs
      generalize s.steps σ = p at hs
      obtain ⟨c, b | b⟩ := p <;> cases a
      · exact ihu ⟨hs, h⟩
      · exact hs.elim
      · exact hs.elim
      · exact ihv ⟨hs, h⟩
  | listCase z c xs ihz ihc ihxs =>
      have hs := ihxs h
      simp only [eval, steps]
      generalize xs.eval ρ = a at hs
      generalize xs.steps σ = p at hs
      obtain ⟨c, _ | ⟨b, m⟩⟩ := p <;> cases a
      · exact ihz h
      · exact hs.elim
      · exact hs.elim
      · exact ihc ⟨hs.2, hs.1, h⟩
  | listFold z c xs ihz ihc ihxs =>
      exact listFold_same (fun a b l m x y hab hl hxy => ihc (ρ := (x, l, a, ρ)) (σ := (y, m, b, σ))
        ⟨hxy, hl, hab, h⟩) _ _ (ihxs h) [] [] _ _
        (fun _ _ _ hxy => hxy) _ (ihz h)
  | lam body ih => exact fun x y hxy => ih ⟨hxy, h⟩
  | app f u ihf ihu => exact ihf h _ _ (ihu h)
  | letIn e body ihe ihb => exact ihb ⟨ihe h, h⟩

#print axioms IRExpr.eval_count
#print axioms IRExpr.steps_same
end Feijoa.Extract
