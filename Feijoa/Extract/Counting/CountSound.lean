import Feijoa.Extract.Counting.Defs
import Feijoa.Extract.CoreIR.StepsSound

/-!
# The function that counts returns the count (ADR-33)

`IRExpr.countFun_sound`: for every program and all arguments, the function that `IRExpr.countFun` makes
returns the steps and the result of `IRExpr.runSteps`, which is what `feijoa extract --run --steps` prints.

The two count in different ways. `IRExpr.evalSteps` passes the count so far along, so that a long loop
needs no stack, and a run returns the steps of its own part. `Agree` relates their values: data is equal,
and a function in the first adds to the count what the function in the second returns.
-/

namespace Feijoa.Extract

def Agree : (A : IRTy) → A.denoteC → A.withSteps.denote → Prop
  | .unit, _, _ => True
  | .bool, a, b => a = b
  | .nat, a, b => a = b
  | .pair A B, a, b => Agree A a.1 b.1 ∧ Agree B a.2 b.2
  | .sum A _, .inl a, .inl b => Agree A a b
  | .sum _ B, .inr a, .inr b => Agree B a b
  | .sum _ _, _, _ => False
  | .list A, l, m => SameList (Agree A) l m
  | .arr A B, f, g => ∀ x y, Agree A x y → ∀ c, (f x c).1 = c + (g y).1 ∧ Agree B (f x c).2 (g y).2

/-- `f` adds the steps of `p` to any count, and has its value. -/
def RunAgree (A : IRTy) (f : Counted A.denoteC) (p : Nat × A.withSteps.denote) : Prop :=
  ∀ c, (f c).1 = c + p.1 ∧ Agree A (f c).2 p.2

/-- The variables have the same values. -/
structure AgreeEnv {Γ : List IRTy} (σ : EnvC Γ) (τ : EnvS Γ) : Prop where
  get : ∀ {A : IRTy} (m : IRMem Γ A), Agree A (EnvC.get m σ) (EnvS.get m τ)

theorem AgreeEnv.cons {Γ : List IRTy} {σ : EnvC Γ} {τ : EnvS Γ} {A : IRTy} {a : A.denoteC}
    {b : A.withSteps.denote} (h : AgreeEnv σ τ) (hab : Agree A a b) :
    AgreeEnv (Γ := A :: Γ) (a, σ) (b, τ) where
  get
    | .here => hab
    | .there m => h.get m

/-! ## Renamings and the smart constructors -/

theorem Ren.get_env {A : IRTy} : ∀ {Δ Γ : List IRTy} (r : Ren Δ Γ) (m : IRMem Γ A) (ρ : EnvS Δ),
    EnvS.get (r.get m) ρ = EnvS.get m (r.env ρ)
  | _, _, .id, _, _ => rfl
  | _, _, .skip r, m, (_, ρ) => r.get_env m ρ
  | _, _, .lift _, .here, _ => rfl
  | _, _, .lift r, .there m, (_, ρ) => r.get_env m ρ
  | _, _, .inst _, .here, _ => rfl
  | _, _, .inst _, .there _, _ => rfl
  | _, _, .comp r q, m, ρ => (r.get_env (q.get m) ρ).trans (q.get_env m (r.env ρ))

theorem Ren.comp'_env {Δ Θ Γ : List IRTy} (r : Ren Δ Θ) (q : Ren Θ Γ) (ρ : EnvS Δ) :
    (r.comp' q).env ρ = q.env (r.env ρ) := by
  cases r <;> first | rfl | (cases q <;> rfl)

theorem eval_renRun {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) (e : StepExpr .run Γ A) (ρ : EnvS Δ) :
    (e.renRun r).eval ρ = e.eval (r.env ρ) := by
  cases e <;> rfl

theorem eval_renValue {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) (v : StepExpr .value Γ A) (ρ : EnvS Δ) :
    (v.renValue r).eval ρ = v.eval (r.env ρ) := by
  cases v <;> first | rfl | exact r.get_env _ ρ

theorem eval_tick' {Γ : List IRTy} {A : IRTy} (n : Nat) (e : StepExpr .run Γ A) (ρ : EnvS Γ) :
    (e.tick' n).eval ρ = (n + (e.eval ρ).1, (e.eval ρ).2) := by
  cases e <;> first | rfl | exact Prod.ext (Nat.add_assoc _ _ _) rfl

theorem eval_appLam {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run (A :: Γ) B) (u : StepExpr .value Γ A)
    (ρ : EnvS Γ) : (e.appLam u).eval ρ = e.eval (u.eval ρ, ρ) := by
  cases u <;> first | rfl | exact eval_renRun _ e ρ

theorem eval_app' {Γ : List IRTy} {A B : IRTy} (f : StepExpr .value Γ (.arr A B)) (u : StepExpr .value Γ A)
    (ρ : EnvS Γ) : (f.app' u).eval ρ = f.eval ρ (u.eval ρ) := by
  unfold StepExpr.app'
  split
  · exact eval_appLam _ _ _
  · exact (eval_appLam _ _ _).trans (eval_renRun _ _ _)
  · rfl

theorem eval_bnd' {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run Γ A) (k : StepExpr .run (A :: Γ) B)
    (ρ : EnvS Γ) :
    (e.bnd' k).eval ρ = ((e.eval ρ).1 + (k.eval ((e.eval ρ).2, ρ)).1, (k.eval ((e.eval ρ).2, ρ)).2) := by
  cases k with
  | ret n v =>
      cases n with
      | zero =>
          cases v with
          | var m => cases m <;> rfl
          | _ => rfl
      | succ n => rfl
  | _ => rfl

/-! ## The loops -/

section Loops
variable {A B C : IRTy}

/-- A recursion that has done `k` turns, and has `r` left. -/
theorem natFoldLoopC_agree {s : Nat → A.denoteC → Counted A.denoteC}
    {t : Nat → A.withSteps.denote → Nat × A.withSteps.denote}
    (h : ∀ k a b, Agree A a b → RunAgree A (s k a) (t k b)) (w : Nat → Nat × A.withSteps.denote)
    (hw : ∀ k, w (k + 1) = (1 + ((w k).1 + (t k (w k).2).1), (t k (w k).2).2)) :
    ∀ (r k : Nat) (a : A.denoteC) (c : Nat), Agree A a (w k).2 →
      (natFoldLoopC s r k a (c + (w k).1)).1 = c + (w (k + r)).1 ∧
      Agree A (natFoldLoopC s r k a (c + (w k).1)).2 (w (k + r)).2
  | 0, _, _, _, ha => ⟨rfl, ha⟩
  | r + 1, k, a, c, ha => by
      have hs := h k a (w k).2 ha (c + (w k).1 + 1)
      have ih := natFoldLoopC_agree h w hw r (k + 1) (s k a (c + (w k).1 + 1)).2 c (by rw [hw]; exact hs.2)
      have e : (s k a (c + (w k).1 + 1)).1 = c + (w (k + 1)).1 := by rw [hs.1, hw]; simp only; omega
      rw [← e, show k + 1 + r = k + (r + 1) by omega] at ih
      exact ih

theorem natFoldFunHostC_agree {ε : Type} {z : A.denoteC → Counted B.denoteC}
    {body : A.denoteC × (A.denoteC → Counted B.denoteC) × Nat × ε → Counted B.denoteC} {ρ : ε}
    {z' : A.withSteps.denote → Nat × B.withSteps.denote}
    {t : Nat → (A.withSteps.denote → Nat × B.withSteps.denote) → A.withSteps.denote → Nat × B.withSteps.denote}
    (hz : Agree (.arr A B) z z')
    (h : ∀ k f g, Agree (.arr A B) f g → ∀ a b, Agree A a b → ∀ c,
      (body (a, f, k, ρ) (c + 1)).1 = c + (t k g b).1 ∧ Agree B (body (a, f, k, ρ) (c + 1)).2 (t k g b).2) :
    ∀ n, Agree (.arr A B) (natFoldFunHostC (fun _ => z) body ρ n) (natRecS z' t n)
  | 0 => hz
  | k + 1 => fun a b hab c => h k _ _ (natFoldFunHostC_agree hz h k) a b hab c

theorem listFoldFunHostC_agree {ε : Type} {z : B.denoteC → Counted C.denoteC}
    {body : B.denoteC × (B.denoteC → Counted C.denoteC) × List A.denoteC × A.denoteC × ε → Counted C.denoteC}
    {ρ : ε} {z' : B.withSteps.denote → Nat × C.withSteps.denote}
    {t : A.withSteps.denote → List A.withSteps.denote → (B.withSteps.denote → Nat × C.withSteps.denote) →
      B.withSteps.denote → Nat × C.withSteps.denote}
    (hz : Agree (.arr B C) z z')
    (h : ∀ x y l m f g, Agree A x y → SameList (Agree A) l m → Agree (.arr B C) f g → ∀ a b, Agree B a b →
      ∀ c, (body (a, f, l, x, ρ) (c + 1)).1 = c + (t y m g b).1 ∧
        Agree C (body (a, f, l, x, ρ) (c + 1)).2 (t y m g b).2) :
    ∀ l m, SameList (Agree A) l m →
      Agree (.arr B C) (listFoldFunHostC z body ρ l) (listRecS z' t m)
  | [], [], _ => hz
  | _ :: l, _ :: m, hl => fun a b hab c =>
      h _ _ _ _ _ _ hl.1 hl.2 (listFoldFunHostC_agree hz h l m hl.2) a b hab c
  | [], _ :: _, hl => hl.elim
  | _ :: _, [], hl => hl.elim

/-- The loop over a list starts at its end, and `l'` is what is left of it to do. -/
theorem listFoldLoopC_agree {f : A.denoteC → List A.denoteC → B.denoteC → Counted B.denoteC}
    {t : A.withSteps.denote → List A.withSteps.denote → B.withSteps.denote → Nat × B.withSteps.denote}
    (h : ∀ x y l m a b, Agree A x y → SameList (Agree A) l m → Agree B a b → RunAgree B (f x l a) (t y m b))
    (z : B.denoteC) (z' : B.withSteps.denote) (hz : Agree B z z')
    (w : List A.withSteps.denote → Nat × B.withSteps.denote) (hw0 : w [] = (0, z'))
    (hw : ∀ y m, w (y :: m) = (1 + ((w m).1 + (t y m (w m).2).1), (t y m (w m).2).2)) :
    ∀ l m, SameList (Agree A) l m → ∀ l' c, ∃ a, Agree B a (w m).2 ∧
      listFoldLoopC f (revSuffixes l l') z c = listFoldLoopC f l' a (c + (w m).1)
  | [], [], _, l', c => ⟨z, by rw [hw0]; exact hz, by rw [hw0]; rfl⟩
  | x :: l, y :: m, hl, l', c => by
      obtain ⟨a, ha, he⟩ := listFoldLoopC_agree h z z' hz w hw0 hw l m hl.2 ((x, l) :: l') c
      have hs := h x y l m a (w m).2 hl.1 hl.2 ha (c + (w m).1 + 1)
      refine ⟨(f x l a (c + (w m).1 + 1)).2, by rw [hw]; exact hs.2, ?_⟩
      show listFoldLoopC f (revSuffixes l ((x, l) :: l')) z c = _
      rw [he]
      show listFoldLoopC f l' (f x l a (c + (w m).1 + 1)).2 (f x l a (c + (w m).1 + 1)).1 = _
      rw [hs.1, hw]
      congr 1; simp only; omega
  | [], _ :: _, hl, _, _ => hl.elim
  | _ :: _, [], hl, _, _ => hl.elim

/-! ### Folds that can stop -/

/-- `RunAgree` for a run that starts later: the count before it has two parts. -/
theorem RunAgree.at {f : Counted A.denoteC} {p : Nat × A.withSteps.denote} (h : RunAgree A f p) {c d n : Nat}
    (hc : c = d + n) : (f c).1 = d + (n + p.1) ∧ Agree A (f c).2 p.2 :=
  ⟨by rw [(h c).1, hc, Nat.add_assoc], (h c).2⟩

/-- What the waiting steps make of a value. The first of the list is the last to have started. -/
def unwindS (k q : A.withSteps.denote → Nat × A.withSteps.denote) (v : A.withSteps.denote) :
    Nat × A.withSteps.denote :=
  (1 + ((k v).1 + (q (k v).2).1), (q (k v).2).2)

theorem unwindC_cons_agree {k : A.denoteC → Counted A.denoteC} {ks : List (A.denoteC → Counted A.denoteC)}
    {j q : A.withSteps.denote → Nat × A.withSteps.denote} (hk : Agree (.arr A A) k j)
    (hq : Agree (.arr A A) (unwindC ks) q) : Agree (.arr A A) (unwindC (k :: ks)) (unwindS j q) := by
  intro x y hxy c
  have h1 := hk x y hxy (c + 1)
  have h2 := hq _ _ h1.2 (k x (c + 1)).1
  refine ⟨?_, h2.2⟩
  show (unwindC ks (k x (c + 1)).2 (k x (c + 1)).1).1 = _
  rw [h2.1, h1.1]; simp only [unwindS]; omega

theorem resumeC_agree {o : FoldStepC A.denoteC} {p : A.step.withSteps.denote} (h : Agree A.step o p) :
    Agree (.arr A A) (resumeC o) (resumeS p) := by
  intro v w hv c
  match o, p, h with
  | .inl _, .inl _, h => exact ⟨rfl, h⟩
  | .inr (.inl _), .inr (.inl _), _ => exact ⟨rfl, hv⟩
  | .inr (.inr _), .inr (.inr _), h => exact h v w hv c
  | .inl _, .inr _, h => exact h.elim
  | .inr _, .inl _, h => exact h.elim
  | .inr (.inl _), .inr (.inr _), h => exact h.elim
  | .inr (.inr _), .inr (.inl _), h => exact h.elim

section Stop
variable {z : Counted A.denoteC} {z' : Nat × A.withSteps.denote}
  {s : Nat → Counted (FoldStepC A.denoteC)} {t : Nat → Nat × A.step.withSteps.denote}

/-- `r` turns up from `k`, after the run `p`. -/
def redoFrom (t : Nat → Nat × A.step.withSteps.denote) : Nat → Nat → Nat × A.withSteps.denote →
    Nat × A.withSteps.denote
  | 0, _, p => p
  | r + 1, k, p => redoFrom t r (k + 1) (redoS p (t k))

theorem redoFrom_add (n : Nat) : ∀ (r k : Nat) (p : Nat × A.withSteps.denote),
    redoFrom t r k (n + p.1, p.2) = (n + (redoFrom t r k p).1, (redoFrom t r k p).2)
  | 0, _, _ => rfl
  | r + 1, k, p => by
      rw [redoFrom, redoFrom, ← redoFrom_add n r (k + 1)]
      congr 1
      simp only [redoS, Nat.add_assoc]

theorem resumeLoopC_agree (h : ∀ k, RunAgree A.step (s k) (t k)) : ∀ (r k : Nat) (a : A.denoteC)
    (p : Nat × A.withSteps.denote) (c : Nat), Agree A a p.2 →
      (resumeLoopC s r k a (c + p.1)).1 = c + (redoFrom t r k p).1 ∧
      Agree A (resumeLoopC s r k a (c + p.1)).2 (redoFrom t r k p).2
  | 0, _, _, _, _, ha => ⟨rfl, ha⟩
  | r + 1, k, a, p, c, ha => by
      have hs := h k (c + p.1 + 1)
      have hr := resumeC_agree hs.2 _ _ ha (s k (c + p.1 + 1)).1
      have ih := resumeLoopC_agree h r (k + 1) _ (redoS p (t k)) c hr.2
      have e : (resumeC (s k (c + p.1 + 1)).2 a (s k (c + p.1 + 1)).1).1 = c + (redoS p (t k)).1 := by
        rw [hr.1, hs.1]; simp only [redoS]; omega
      rw [← e] at ih
      exact ih

theorem natFoldStopTwiceC_agree (hz : RunAgree A z z') (h : ∀ k, RunAgree A.step (s k) (t k)) :
    ∀ (n up : Nat), RunAgree A (natFoldStopTwiceC z s n up) (redoFrom t up n (stopTwiceS z' t n))
  | 0, up, c => by
      have hc := hz c
      have := resumeLoopC_agree h up 0 (z c).2 z' c hc.2
      rw [← hc.1] at this
      exact this
  | k + 1, up, c => by
      have hk := h k (c + 1)
      simp only [natFoldStopTwiceC, stopTwiceS]
      generalize ho : t k = o at hk ⊢
      generalize s k (c + 1) = p at hk ⊢
      obtain ⟨c', p⟩ := p
      obtain ⟨n, o⟩ := o
      obtain ⟨rfl, hk⟩ := hk
      match p, o, hk with
      | .inl v, .inl w, hk =>
          have := resumeLoopC_agree h up (k + 1) v (1 + (n + 0), w) c hk
          rw [show c + (1 + (n + 0)) = c + 1 + n by omega] at this
          exact this
      | .inr _, .inr _, _ =>
          have := natFoldStopTwiceC_agree hz h k (up + 1) (c + 1 + n)
          simp only [redoFrom, ho] at this
          refine ⟨?_, ?_⟩
          · refine this.1.trans ?_
            rw [show ∀ p : Nat × A.withSteps.denote, (1 + (n + p.1), p.2) = (1 + n + p.1, p.2) from
              fun p => by rw [Nat.add_assoc], redoFrom_add]
            simp only; omega
          · rw [show ∀ p : Nat × A.withSteps.denote, (1 + (n + p.1), p.2) = (1 + n + p.1, p.2) from
              fun p => by rw [Nat.add_assoc], redoFrom_add]
            exact this.2
      | .inl _, .inr _, hk => exact hk.elim
      | .inr _, .inl _, hk => exact hk.elim

/-- The run `p`, and then `q` on its value. -/
def thenS (p : Nat × A.withSteps.denote) (q : A.withSteps.denote → Nat × A.withSteps.denote) :
    Nat × A.withSteps.denote :=
  (p.1 + (q p.2).1, (q p.2).2)

theorem RunAgree.unwind {ks : List (A.denoteC → Counted A.denoteC)}
    {q : A.withSteps.denote → Nat × A.withSteps.denote} (hq : Agree (.arr A A) (unwindC ks) q)
    {v : A.denoteC} {p : Nat × A.withSteps.denote} {c d : Nat} (hc : c = d + p.1) (hv : Agree A v p.2) :
    (unwindC ks v c).1 = d + (thenS p q).1 ∧ Agree A (unwindC ks v c).2 (thenS p q).2 := by
  have h := hq v p.2 hv c
  exact ⟨by rw [h.1, hc]; simp only [thenS]; omega, h.2⟩

theorem natFoldStopLoopC_agree (hz : RunAgree A z z') (h : ∀ k, RunAgree A.step (s k) (t k)) :
    ∀ (n room : Nat) (ks : List (A.denoteC → Counted A.denoteC))
      (q : A.withSteps.denote → Nat × A.withSteps.denote), Agree (.arr A A) (unwindC ks) q →
      RunAgree A (natFoldStopLoopC z s n room ks) (thenS (stopFoldS z' t n room) q)
  | 0, room, ks, q, hq, c => RunAgree.unwind hq (hz c).1 (hz c).2
  | k + 1, room, ks, q, hq, c => by
      have hk := h k (c + 1)
      simp only [natFoldStopLoopC, stopFoldS]
      generalize ho : t k = o at hk ⊢
      generalize s k (c + 1) = p at hk ⊢
      obtain ⟨c', p⟩ := p
      obtain ⟨n, o⟩ := o
      obtain ⟨rfl, hk⟩ := hk
      match p, o, hk with
      | .inl v, .inl w, hk => exact RunAgree.unwind hq (by simp only; omega) hk
      | .inr (.inl _), .inr (.inl _), _ =>
          have := natFoldStopLoopC_agree hz h k room ks q hq (c + 1 + n)
          exact ⟨by rw [this.1]; simp only [thenS]; omega, this.2⟩
      | .inr (.inr f), .inr (.inr g), hk =>
          cases room with
          | zero =>
              have h1 := natFoldStopTwiceC_agree hz h k 1 (c + 1 + n)
              simp only [redoFrom, ho] at h1
              exact RunAgree.unwind hq (by simp only; rw [h1.1]; omega) h1.2
          | succ room =>
              have := natFoldStopLoopC_agree hz h k room (f :: ks) (unwindS g q)
                (unwindC_cons_agree hk hq) (c + 1 + n)
              exact ⟨by rw [this.1]; simp only [thenS, unwindS]; omega, this.2⟩
      | .inl _, .inr _, hk => exact hk.elim
      | .inr _, .inl _, hk => exact hk.elim
      | .inr (.inl _), .inr (.inr _), hk => exact hk.elim
      | .inr (.inr _), .inr (.inl _), hk => exact hk.elim
end Stop

/-- What `StepExpr.stopStep` computes from the step `o` and the recursive run `p`. -/
def stopStepS (p : Nat × A.withSteps.denote) (o : A.step.withSteps.denote) : Nat × A.withSteps.denote :=
  match o with
  | .inl v => (0, v)
  | .inr (.inl _) => p
  | .inr (.inr f) => thenS p fun v => (1 + (f v).1, (f v).2)

theorem listFoldStopLoopC_agree {z : Counted B.denoteC} {z' : Nat × B.withSteps.denote}
    {f : A.denoteC → List A.denoteC → Counted (FoldStepC B.denoteC)}
    {t : A.withSteps.denote → List A.withSteps.denote → Nat × B.step.withSteps.denote}
    (hz : RunAgree B z z')
    (h : ∀ x y l m, Agree A x y → SameList (Agree A) l m → RunAgree B.step (f x l) (t y m))
    (w : List A.withSteps.denote → Nat × B.withSteps.denote) (hw0 : w [] = z')
    (hw : ∀ y m, w (y :: m) = (1 + ((t y m).1 + (stopStepS (w m) (t y m).2).1), (stopStepS (w m) (t y m).2).2)) :
    ∀ l m, SameList (Agree A) l m → ∀ (ks : List (B.denoteC → Counted B.denoteC))
      (q : B.withSteps.denote → Nat × B.withSteps.denote), Agree (.arr B B) (unwindC ks) q →
      RunAgree B (listFoldStopLoopC z f l ks) (thenS (w m) q)
  | [], [], _, ks, q, hq, c => by rw [hw0]; exact RunAgree.unwind hq (hz c).1 (hz c).2
  | x :: l, y :: m, hl, ks, q, hq, c => by
      have hk := h x y l m hl.1 hl.2 (c + 1)
      simp only [listFoldStopLoopC, hw]
      generalize t y m = o at hk ⊢
      generalize f x l (c + 1) = p at hk ⊢
      obtain ⟨c', p⟩ := p
      obtain ⟨n, o⟩ := o
      obtain ⟨rfl, hk⟩ := hk
      match p, o, hk with
      | .inl v, .inl w, hk => exact RunAgree.unwind hq (by simp only [stopStepS]; omega) hk
      | .inr (.inl _), .inr (.inl _), _ =>
          have := listFoldStopLoopC_agree hz h w hw0 hw l m hl.2 ks q hq (c + 1 + n)
          exact ⟨by rw [this.1]; simp only [thenS, stopStepS]; omega, this.2⟩
      | .inr (.inr f'), .inr (.inr g), hk =>
          have := listFoldStopLoopC_agree hz h w hw0 hw l m hl.2 (f' :: ks) (unwindS g q)
            (unwindC_cons_agree hk hq) (c + 1 + n)
          exact ⟨by rw [this.1]; simp only [thenS, unwindS, stopStepS]; omega, this.2⟩
      | .inl _, .inr _, hk => exact hk.elim
      | .inr _, .inl _, hk => exact hk.elim
      | .inr (.inl _), .inr (.inr _), hk => exact hk.elim
      | .inr (.inr _), .inr (.inl _), hk => exact hk.elim
  | [], _ :: _, hl, _, _, _, _ => hl.elim
  | _ :: _, [], hl, _, _, _, _ => hl.elim

theorem natPowLoopC_steps : ∀ fuel a n c, (natPowLoopC fuel a n c).1 = c + powSteps fuel n
  | 0, _, _, _ => rfl
  | fuel + 1, a, n, c => by
      simp only [natPowLoopC, powSteps]
      split
      · rfl
      · have ih := natPowLoopC_steps fuel a (n / 2) c
        split <;> simp only [ih] <;> omega


end Loops

/-! ## The program -/

/-- `p` computes the count and the value `q`, from the count `c`. Its calls, branches and loops take `n` steps
    together, and `τ'` has their values. -/
structure Flat.Does {Δ : List IRTy} {A : IRTy} (p : Flat Δ A) (τ : EnvS Δ) (c : Nat) (q : Nat × A.denoteC)
    (n : Nat) (τ' : EnvS p.after) : Prop where
  past : p.past.env τ' = τ
  runs : ∀ {B : IRTy} (k : StepExpr .run p.after B),
    (p.runs.andThen k).eval τ = (n + (k.eval τ').1, (k.eval τ').2)
  steps : q.1 = c + (p.steps + n)
  value : Agree A q.2 (p.value.eval τ')

/-- `p` computes what `f` does, from every count. -/
def Flat.Counts {Δ : List IRTy} {A : IRTy} (p : Flat Δ A) (τ : EnvS Δ) (f : Counted A.denoteC) : Prop :=
  ∀ c, ∃ n τ', p.Does τ c (f c) n τ'

namespace Flat
variable {Δ : List IRTy} {A B : IRTy} {τ : EnvS Δ} {c : Nat}

theorem pure_counts {v : StepExpr .value Δ A} {a : A.denoteC} (h : Agree A a (v.eval τ)) :
    (pure v).Counts τ (fun c => (c + 1, a)) := fun _ =>
  ⟨0, τ, rfl, fun k => by rw [Nat.zero_add]; rfl, rfl, h⟩

theorem Does.map {p : Flat Δ A} {q : Nat × A.denoteC} {n : Nat} {τ' : EnvS p.after} (h : p.Does τ c q n τ')
    {f : StepExpr .value p.after A → StepExpr .value p.after B} {b : B.denoteC}
    (hb : Agree B b ((f p.value).eval τ')) : (p.map f).Does τ c (q.1 + 1, b) n τ' :=
  ⟨h.past, h.runs, by show q.1 + 1 = c + (p.steps + 1 + n); rw [h.steps]; omega, hb⟩

theorem seq'_eval : ∀ {Γ Θ Ξ : List IRTy} (p : Runs Γ Θ) (q : Runs Θ Ξ) (k : StepExpr .run Ξ B) (ρ : EnvS Γ),
    ((p.seq' q).andThen k).eval ρ = (p.andThen (q.andThen k)).eval ρ := by
  intro Γ Θ Ξ p q k ρ
  cases p <;> first | rfl | (cases q <;> rfl)

theorem Does.seq {p : Flat Δ A} {q : Nat × A.denoteC} {n1 : Nat} {τ1 : EnvS p.after} (h1 : p.Does τ c q n1 τ1)
    {r : Flat p.after B} {q2 : Nat × B.denoteC} {n2 : Nat} {τ2 : EnvS r.after} (h2 : r.Does τ1 q.1 q2 n2 τ2) :
    (p.seq r).Does τ c q2 (n1 + n2) τ2 where
  past := (Ren.comp'_env _ _ _).trans ((congrArg p.past.env h2.past).trans h1.past)
  runs {C} (k : StepExpr .run r.after C) := by
    refine (seq'_eval p.runs r.runs k τ).trans ((h1.runs _).trans ?_)
    rw [h2.runs, Nat.add_assoc]
  steps := by show _ = c + (p.steps + r.steps + (n1 + n2)); rw [h2.steps, h1.steps]; omega
  value := h2.value

theorem Does.call {p : Flat Δ A} {q : Nat × A.denoteC} {n : Nat} {τ' : EnvS p.after} (h : p.Does τ c q n τ')
    {e : StepExpr .run p.after B} {q' : Nat × B.denoteC} {r : Nat × B.withSteps.denote} (hr : e.eval τ' = r)
    (hq : q'.1 = q.1 + 1 + r.1 ∧ Agree B q'.2 r.2) :
    (p.call e).Does τ c q' (n + r.1) (r.2, τ') where
  past := h.past
  runs {C} (k : StepExpr .run (B :: p.after) C) := by
    refine (seq'_eval p.runs (.one e) k τ).trans ((h.runs _).trans ?_)
    show (n + ((e.bnd' k).eval τ').1, ((e.bnd' k).eval τ').2) = _
    rw [eval_bnd', hr, Nat.add_assoc]
  steps := by show _ = c + (p.steps + 1 + (n + r.1)); rw [hq.1, h.steps]; omega
  value := hq.2

theorem Counts.run {p : Flat Δ A} {f : Counted A.denoteC} (h : p.Counts τ f) (m c : Nat) :
    (f (c + m)).1 = c + ((p.run m).eval τ).1 ∧ Agree A (f (c + m)).2 ((p.run m).eval τ).2 := by
  obtain ⟨n, τ', h⟩ := h (c + m)
  unfold Flat.run
  rw [eval_tick', h.runs]
  exact ⟨by rw [h.steps]; simp only [StepExpr.eval]; omega, h.value⟩

theorem Counts.run0 {p : Flat Δ A} {f : Counted A.denoteC} (h : p.Counts τ f) :
    RunAgree A f ((p.run 0).eval τ) := h.run 0

/-- The value of `p`, after `r` has run as well. -/
theorem Does.value_ren {p : Flat Δ A} {q : Nat × A.denoteC} {n1 : Nat} {τ1 : EnvS p.after}
    (h1 : p.Does τ c q n1 τ1) {r : Flat p.after B} {c' : Nat} {q2 : Nat × B.denoteC} {n2 : Nat} {τ2 : EnvS r.after}
    (h2 : r.Does τ1 c' q2 n2 τ2) : Agree A q.2 ((p.value.renValue r.past).eval τ2) := by
  rw [eval_renValue, h2.past]
  exact h1.value

theorem Does.env {p : Flat Δ A} {q : Nat × A.denoteC} {n : Nat} {τ' : EnvS p.after} (h : p.Does τ c q n τ')
    {Γ : List IRTy} {σ : EnvC Γ} {r : Ren Δ Γ} (hr : AgreeEnv σ (r.env τ)) :
    AgreeEnv σ ((p.past.comp' r).env τ') := by
  rw [Ren.comp'_env, h.past]
  exact hr

end Flat

/-- **`e.flat` computes what `e` does**, with the same steps. -/
theorem IRExpr.flat_counts {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} (r : Ren Δ Γ)
    {σ : EnvC Γ} {τ : EnvS Δ}, AgreeEnv σ (r.env τ) → (e.flat r).Counts τ (e.evalSteps σ) := by
  induction e with
  | var m => exact fun r σ τ hr => Flat.pure_counts (v := .var (r.get m)) (by rw [StepExpr.eval, r.get_env]; exact hr.get m)
  | unitLit | nil => exact fun r σ τ hr => Flat.pure_counts trivial
  | bLit _ | nLit _ => exact fun r σ τ hr => Flat.pure_counts rfl
  | lam b ih => exact fun r σ τ hr => Flat.pure_counts fun x y hxy => (ih r.lift (hr.cons hxy)).run0
  | succ e ih | inl e ih | inr e ih =>
      intro Δ r σ τ hr c
      obtain ⟨n, τ', h⟩ := ih r hr c
      exact ⟨n, τ', h.map (by first | exact congrArg Nat.succ h.value | exact h.value)⟩
  | fst e ih =>
      intro Δ r σ τ hr c
      obtain ⟨n, τ', h⟩ := ih r hr c
      exact ⟨n, τ', h.map h.value.1⟩
  | snd e ih =>
      intro Δ r σ τ hr c
      obtain ⟨n, τ', h⟩ := ih r hr c
      exact ⟨n, τ', h.map h.value.2⟩
  | pair a b iha ihb | cons a b iha ihb =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := iha r hr c
      obtain ⟨n2, τ2, h2⟩ := ihb _ (h1.env hr) (a.evalSteps σ c).1
      exact ⟨_, _, (h1.seq h2).map ⟨h1.value_ren h2, h2.value⟩⟩
  | natOp o a b iha ihb =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := iha r hr c
      obtain ⟨n2, τ2, h2⟩ := ihb _ (h1.env hr) (a.evalSteps σ c).1
      have ha : (a.evalSteps σ c).2 = _ := h1.value_ren h2
      have hb : (b.evalSteps σ (a.evalSteps σ c).1).2 = _ := h2.value
      cases o with
      | pow =>
          refine ⟨_, _, (h1.seq h2).call rfl ?_⟩
          show (natPowLoopC _ _ _ _).1 = _ ∧ (natPowLoopC _ _ _ _).2 = _
          rw [natPowLoopC_steps, natPowLoopC_eq, ha, hb]
          exact ⟨rfl, rfl⟩
      | _ => exact ⟨_, _, (h1.seq h2).map (congr (congrArg (NatOp.eval _) ha) hb)⟩
  | app f u ihf ihu =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihf r hr c
      obtain ⟨n2, τ2, h2⟩ := ihu _ (h1.env hr) (f.evalSteps σ c).1
      exact ⟨_, _, (h1.seq h2).call (eval_app' _ _ _) (h1.value_ren h2 _ _ h2.value _)⟩
  | letIn e body ihe ihb =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihe r hr c
      exact ⟨_, _, h1.call (eval_app' _ _ _) ((ihb (e.flat r |>.past.comp' r).lift ((h1.env hr).cons h1.value)).run0 _)⟩
  | ite b t e ihb iht ihe =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihb r hr c
      refine ⟨_, _, h1.call rfl ?_⟩
      have hb : (b.evalSteps σ c).2 = _ := h1.value
      simp only [IRExpr.evalSteps, StepExpr.eval, ← hb]
      split
      · exact (iht _ (h1.env hr)).run0 _
      · exact (ihe _ (h1.env hr)).run0 _
  | natCase z s n ihz ihs ihn =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihn r hr c
      refine ⟨_, _, h1.call rfl ?_⟩
      have hn : (n.evalSteps σ c).2 = _ := h1.value
      have hr' := h1.env hr
      simp only [IRExpr.evalSteps, StepExpr.eval, ← hn]
      generalize n.evalSteps σ c = q
      obtain ⟨c, _ | k⟩ := q
      · exact (ihz _ hr').run0 _
      · exact (ihs (Ren.lift _) (hr'.cons (A := .nat) rfl)).run0 _
  | sumCase u v s ihu ihv ihs =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihs r hr c
      refine ⟨_, _, h1.call rfl ?_⟩
      have hs := h1.value
      have hr' := h1.env hr
      simp only [IRExpr.evalSteps, StepExpr.eval]
      generalize (s.flat r).value.eval τ1 = a at hs ⊢
      generalize s.evalSteps σ c = q at hs ⊢
      obtain ⟨c, b | b⟩ := q <;> cases a
      · exact (ihu (Ren.lift _) (hr'.cons (show Agree _ b _ from hs))).run0 _
      · exact hs.elim
      · exact hs.elim
      · exact (ihv (Ren.lift _) (hr'.cons (show Agree _ b _ from hs))).run0 _
  | listCase z f xs ihz ihf ihxs =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihxs r hr c
      refine ⟨_, _, h1.call rfl ?_⟩
      have hs := h1.value
      have hr' := h1.env hr
      simp only [IRExpr.evalSteps, StepExpr.eval]
      generalize (xs.flat r).value.eval τ1 = a at hs ⊢
      generalize xs.evalSteps σ c = q at hs ⊢
      obtain ⟨c, _ | ⟨b, m⟩⟩ := q <;> cases a
      · exact (ihz _ hr').run0 _
      · exact hs.elim
      · exact hs.elim
      · exact (ihf (Ren.lift (Ren.lift _)) ((hr'.cons hs.1).cons (A := .list _) hs.2)).run0 _
  | natFoldFun z s n ihz ihs ihn =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihz r hr c
      obtain ⟨n2, τ2, h2⟩ := ihn _ (h1.env hr) (z.evalSteps σ c).1
      have hr' := h2.env (h1.env hr)
      refine ⟨_, _, (h1.seq h2).map ?_⟩
      have hn : (n.evalSteps σ (z.evalSteps σ c).1).2 = _ := h2.value
      show Agree (.arr _ _) (natFoldFunHostC _ s.evalSteps σ _) (natRecS _ _ _)
      rw [hn]
      exact natFoldFunHostC_agree (h1.value_ren h2) (fun k f g hfg a b hab c =>
        (ihs (Ren.lift (Ren.lift (Ren.lift _)))
          (((hr'.cons (A := .nat) rfl).cons (A := .arr _ _) hfg).cons hab)).run 1 c) _
  | listFoldFun z s n ihz ihs ihn =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihz r hr c
      obtain ⟨n2, τ2, h2⟩ := ihn _ (h1.env hr) (z.evalSteps σ c).1
      have hr' := h2.env (h1.env hr)
      refine ⟨_, _, (h1.seq h2).map ?_⟩
      exact listFoldFunHostC_agree (h1.value_ren h2) (fun x y l m f g hxy hl hfg a b hab c =>
        (ihs (Ren.lift (Ren.lift (Ren.lift (Ren.lift _))))
          ((((hr'.cons hxy).cons (A := .list _) hl).cons (A := .arr _ _) hfg).cons hab)).run 1 c) _ _ h2.value
  | @natFold Γ A z s n ihz ihs ihn =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihz r hr c
      obtain ⟨n2, τ2, h2⟩ := ihn _ (h1.env hr) (z.evalSteps σ c).1
      have hr' := h2.env (h1.env hr)
      refine ⟨_, _, (h1.seq h2).call rfl ?_⟩
      have hn : (n.evalSteps σ (z.evalSteps σ c).1).2 = _ := h2.value
      show (natFoldLoopC _ (n.evalSteps σ (z.evalSteps σ c).1).2 0 _ _).1 = _ ∧
        Agree _ (natFoldLoopC _ (n.evalSteps σ (z.evalSteps σ c).1).2 0 _ _).2 _
      rw [hn]
      let r' := Ren.lift (A := A) (Ren.skip (A := .pair .nat A) (Ren.lift (A := .nat)
        ((n.flat ((z.flat r).past.comp' r)).past.comp' ((z.flat r).past.comp' r))))
      let w := natRecS (0, ((z.flat r).value.renValue (n.flat ((z.flat r).past.comp' r)).past).eval τ2)
        (fun k ih => StepExpr.eval (.tick 1 (.bnd (.ofPair (.var .here)) ((s.flat r').run 0))) (ih, k, τ2))
      have h := natFoldLoopC_agree (s := fun k ih => s.evalSteps (ih, k, σ))
        (t := fun k a => ((s.flat r').run 0).eval (a, w k, k, τ2))
        (fun k a b hab => (ihs r' ((hr'.cons (A := .nat) (a := k) rfl).cons hab)).run0) w (fun k => rfl)
        ((n.flat ((z.flat r).past.comp' r)).value.eval τ2) 0 _ ((n.evalSteps σ (z.evalSteps σ c).1).1 + 1)
        (h1.value_ren h2)
      rw [Nat.zero_add] at h
      exact h
  | @listFold Γ A B z f xs ihz ihf ihxs =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihz r hr c
      obtain ⟨n2, τ2, h2⟩ := ihxs _ (h1.env hr) (z.evalSteps σ c).1
      have hr' := h2.env (h1.env hr)
      refine ⟨_, _, (h1.seq h2).call rfl ?_⟩
      let r' := Ren.lift (A := B) (Ren.skip (A := .pair .nat B) (Ren.lift (A := .list A) (Ren.lift (A := A)
        ((xs.flat ((z.flat r).past.comp' r)).past.comp' ((z.flat r).past.comp' r)))))
      let w := listRecS (0, ((z.flat r).value.renValue (xs.flat ((z.flat r).past.comp' r)).past).eval τ2)
        (fun h t ih => StepExpr.eval (.tick 1 (.bnd (.ofPair (.var .here)) ((f.flat r').run 0))) (ih, t, h, τ2))
      obtain ⟨a, ha, he⟩ := listFoldLoopC_agree (f := fun h t ih => f.evalSteps (ih, t, h, σ))
        (t := fun y m b => ((f.flat r').run 0).eval (b, w m, m, y, τ2))
        (fun x y l m a b hxy hl hab => (ihf r' (((hr'.cons hxy).cons (A := .list _) hl).cons hab)).run0)
        (z.evalSteps σ c).2 _ (h1.value_ren h2) w rfl (fun _ _ => rfl) _ _ h2.value []
        ((xs.evalSteps σ (z.evalSteps σ c).1).1 + 1)
      have he' : (IRExpr.listFold z f xs).evalSteps σ c = (_, a) := he
      rw [he']
      exact ⟨rfl, ha⟩
  | natFoldStop z s n ihz ihs ihn =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihn r hr c
      have hr' := h1.env hr
      refine ⟨_, _, h1.call rfl ?_⟩
      have hn : (n.evalSteps σ c).2 = _ := h1.value
      show (natFoldStopLoopC _ _ (n.evalSteps σ c).2 _ _ _).1 = _ ∧
        Agree _ (natFoldStopLoopC _ _ (n.evalSteps σ c).2 _ _ _).2 _
      rw [hn]
      exact natFoldStopLoopC_agree (ihz _ hr').run0 (fun k => (ihs (Ren.lift _) (hr'.cons (A := .nat) (a := k) rfl)).run0)
        _ 1000000 [] (fun v => (0, v)) (fun _ _ h _ => ⟨rfl, h⟩) ((n.evalSteps σ c).1 + 1)
  | @listFoldStop Γ A B z f xs ihz ihf ihxs =>
      intro Δ r σ τ hr c
      obtain ⟨n1, τ1, h1⟩ := ihxs r hr c
      have hr' := h1.env hr
      refine ⟨_, _, h1.call rfl ?_⟩
      let r' := Ren.skip (A := .pair .nat B) (Ren.lift (A := .list A) (Ren.lift (A := A) ((xs.flat r).past.comp' r)))
      let w := listRecS (((z.flat ((xs.flat r).past.comp' r)).run 0).eval τ1)
        (fun h t ih => StepExpr.eval (.tick 1 (.bnd ((f.flat r').run 0) (.stopStep .here))) (ih, t, h, τ1))
      exact listFoldStopLoopC_agree (f := fun h t => f.evalSteps (t, h, σ))
        (t := fun y m => ((f.flat r').run 0).eval (w m, m, y, τ1)) (ihz _ hr').run0
        (fun x y l m hxy hl => (ihf r' ((hr'.cons hxy).cons (A := .list _) hl)).run0)
        w rfl (fun y m => by
          simp only [w, listRecS, StepExpr.eval, StepExpr.stopStep, stopStepS, EnvS.get]
          rcases (StepExpr.eval ((f.flat r').run 0) _).2 with v | _ | g <;> rfl) _ _ h1.value []
        (fun v => (0, v)) (fun _ _ h _ => ⟨rfl, h⟩) ((xs.evalSteps σ c).1 + 1)

/-! ## The function of an extracted program -/

/-- `F` makes the calls that wait, for the count that is passed along. -/
inductive ArgVars.AgreeCalls {Δ : List IRTy} (τ : EnvS Δ) : {A B : IRTy} → ArgVars Δ A B →
    (A.denoteC → Counted B.denoteC) → Prop where
  | nil {A : IRTy} : AgreeCalls τ (.nil (A := A)) (fun v c => (c, v))
  | snoc {A B C : IRTy} {as : ArgVars Δ A (.arr B C)} {m : IRMem Δ B} {F : A.denoteC → Counted (IRTy.arr B C).denoteC}
      {a : B.denoteC} : AgreeCalls τ as F → Agree B a (EnvS.get m τ) →
        AgreeCalls τ (.snoc as m) (fun v c => (F v c).2 a ((F v c).1 + 1))

theorem ArgVars.AgreeCalls.weaken {Δ : List IRTy} {τ : EnvS Δ} {X A B : IRTy} {x : X.withSteps.denote}
    {as : ArgVars Δ A B} {F : A.denoteC → Counted B.denoteC} (h : as.AgreeCalls τ F) :
    as.weaken.AgreeCalls (Δ := X :: Δ) (x, τ) F := by
  induction h with
  | nil => exact .nil
  | snoc _ ha ih => exact .snoc ih ha

theorem ArgVars.AgreeCalls.run {Δ : List IRTy} {τ : EnvS Δ} {A B : IRTy} {as : ArgVars Δ A B}
    {F : A.denoteC → Counted B.denoteC} (h : as.AgreeCalls τ F) {f : Counted A.denoteC} {e : StepExpr .run Δ A}
    (he : RunAgree A f (e.eval τ)) : RunAgree B (fun c => F (f c).2 (f c).1) ((as.run e).eval τ) := by
  induction h with
  | nil => exact he
  | @snoc _ _ _ _ F a _ ha ih =>
      intro c
      have h1 := ih c
      have h2 := h1.2 _ _ ha ((F (f c).2 (f c).1).1 + 1)
      refine ⟨h2.1.trans ?_, h2.2⟩
      rw [h1.1]
      show _ = c + (_ + (1 + _))
      simp only [Nat.add_assoc]
      rfl

/-- The inputs of a counted program and those of the function that counts. -/
def AgreeArgs : (ins : List DataTy) → HostArgs ins → EnvS (ins.map DataTy.toIR) → Prop
  | [], _, _ => True
  | D :: ins, a, b => Agree D.toIR (D.toCounted a.1) b.1 ∧ AgreeArgs ins a.2 b.2

theorem DataTy.toSteps_agree : ∀ (D : DataTy) (v : HostTy D), Agree D.toIR (D.toCounted v) (D.toSteps v)
  | .unit, _ => trivial
  | .bool, _ | .nat, _ => rfl
  | .pair A B, (a, b) => ⟨A.toSteps_agree a, B.toSteps_agree b⟩
  | .sum A _, .inl a => A.toSteps_agree a
  | .sum _ B, .inr b => B.toSteps_agree b
  | .list A, l => go A l
where
  go (A : DataTy) : ∀ l : List (HostTy A), SameList (Agree A.toIR) (l.map A.toCounted) (l.map A.toSteps)
    | [] => trivial
    | a :: l => ⟨A.toSteps_agree a, go A l⟩

theorem DataTy.ofSteps_agree : ∀ (D : DataTy) (v : D.toIR.denoteC) (w : D.toIR.withSteps.denote),
    Agree D.toIR v w → D.ofSteps w = D.ofCounted v
  | .unit, _, _, _ => rfl
  | .bool, _, _, h | .nat, _, _, h => h.symm
  | .pair A B, (a, b), (a', b'), h =>
      congr (congrArg Prod.mk (A.ofSteps_agree a a' h.1)) (B.ofSteps_agree b b' h.2)
  | .sum A _, .inl a, .inl b, h => congrArg Sum.inl (A.ofSteps_agree a b h)
  | .sum _ B, .inr a, .inr b, h => congrArg Sum.inr (B.ofSteps_agree a b h)
  | .sum _ _, .inl _, .inr _, h => h.elim
  | .sum _ _, .inr _, .inl _, h => h.elim
  | .list A, l, m, h => go A l m h
where
  go (A : DataTy) : ∀ (l : List A.toIR.denoteC) (m : List A.toIR.withSteps.denote), SameList (Agree A.toIR) l m →
      m.map A.ofSteps = l.map A.ofCounted
    | [], [], _ => rfl
    | a :: l, b :: m, h => congr (congrArg List.cons (A.ofSteps_agree a b h.1)) (go A l m h.2)
    | [], _ :: _, h => h.elim
    | _ :: _, [], h => h.elim

theorem argsSteps_agree : ∀ (ins : List DataTy) (vals : HostArgs ins), AgreeArgs ins vals (argsSteps ins vals)
  | [], _ => trivial
  | D :: ins, (a, as) => ⟨D.toSteps_agree a, argsSteps_agree ins as⟩

theorem countFun_agree (out : DataTy) : ∀ (ins : List DataTy) {Γ Δ : List IRTy} {A : IRTy} (n : Nat) (e : IRExpr Γ A)
    (r : Ren Δ Γ) (as : ArgVars Δ A (DataTy.arrows ins out.toIR)) {σ : EnvC Γ} {τ : EnvS Δ}
    {F : A.denoteC → Counted (DataTy.arrows ins out.toIR).denoteC} (vals : HostArgs ins)
    (args : EnvS (ins.map DataTy.toIR)) (c : Nat), AgreeEnv σ (r.env τ) → as.AgreeCalls τ F → AgreeArgs ins vals args →
      let p := e.evalSteps σ (c + n)
      let q := F p.2 p.1
      let w := (e.countFun ins n r as).eval τ args
      evalArgsC ins out q.2 vals q.1 = (c + w.1, out.ofSteps w.2)
  | [], _, _, _, n, e, r, as, σ, τ, F, vals, args, c, hr, has, hargs => by
      have h := has.run (e.flat_counts r hr).run0 (c + n)
      show ((F _ _).1, out.ofCounted (F _ _).2) = (c + (StepExpr.eval (.tick' n _) τ).1, out.ofSteps (StepExpr.eval (.tick' n _) τ).2)
      rw [eval_tick', h.1, ← out.ofSteps_agree _ _ h.2, Nat.add_assoc]
      rfl
  | D :: ins, _, _, _, n, e, r, as, σ, τ, F, vals, args, c, hr, has, hargs => by
      have general : IRExpr.countFun (D :: ins) n e r as =
            .arg (e.countFun ins n r.skip (.snoc as.weaken .here)) →
          evalArgsC (D :: ins) out (F (e.evalSteps σ (c + n)).2 (e.evalSteps σ (c + n)).1).2 vals
              (F (e.evalSteps σ (c + n)).2 (e.evalSteps σ (c + n)).1).1 =
            (c + ((e.countFun (D :: ins) n r as).eval τ args).1,
              out.ofSteps ((e.countFun (D :: ins) n r as).eval τ args).2) := by
        intro he
        rw [he]
        exact countFun_agree out ins n e r.skip _ vals.2 args.2 c hr (.snoc has.weaken hargs.1) hargs.2
      cases e with
      | lam b =>
          cases as with
          | nil =>
              cases has
              exact countFun_agree out ins (n + 2) b r.lift .nil vals.2 args.2 c (hr.cons hargs.1) .nil hargs.2
          | snoc as m => exact general rfl
      | _ => exact general rfl

/-- **The function that counts returns what `feijoa extract --run --steps` prints**: the steps and the result
    of the program, for all arguments. -/
theorem ExtractedProg.stepFun_sound (p : ExtractedProg) (vals : HostArgs p.sig.inputs) :
    p.ir.runSteps p.sig vals =
      ((p.stepFun.eval () (argsSteps _ vals)).1, p.sig.output.ofSteps (p.stepFun.eval () (argsSteps _ vals)).2) := by
  have h := countFun_agree p.sig.output p.sig.inputs 0 p.ir .id .nil (σ := ()) (τ := ()) vals
    (argsSteps _ vals) 0 ⟨fun m => nomatch m⟩ .nil (argsSteps_agree _ vals)
  exact h.trans (congrArg (Prod.mk · _) (Nat.zero_add _))

end Feijoa.Extract
