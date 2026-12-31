import Feijoa.Extract.CoreIR.Steps

/-!
# The value that comes with the count is the program's own (ADR-33)

`IRExpr.evalSteps_same` relates `IRExpr.evalSteps` to `IRExpr.eval`, and `IRExpr.runSteps_eq` says what
follows for a whole program: whatever the count, the result is the one that `evalArgs` gives.
-/

namespace Feijoa.Extract

/-- Two lists of the same length whose items are related. -/
def SameList {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: m => R a b ∧ SameList R l m
  | _, _ => False

/-- A value and a value of a counted program are the same: data is equal, and functions take the same
    arguments to the same results, whatever the count before the call. -/
def Same : (A : IRTy) → A.denote → A.denoteC → Prop
  | .unit, _, _ => True
  | .bool, a, b => a = b
  | .nat, a, b => a = b
  | .pair A B, a, b => Same A a.1 b.1 ∧ Same B a.2 b.2
  | .sum A _, .inl a, .inl b => Same A a b
  | .sum _ B, .inr a, .inr b => Same B a b
  | .sum _ _, _, _ => False
  | .list A, l, m => SameList (Same A) l m
  | .arr A B, f, g => ∀ x y c, Same A x y → Same B (f x) (g y c).2

def SameEnv : (Γ : List IRTy) → EnvIR Γ → EnvC Γ → Prop
  | [], _, _ => True
  | A :: Γ, a, b => Same A a.1 b.1 ∧ SameEnv Γ a.2 b.2

theorem SameEnv.get {A : IRTy} : ∀ {Γ : List IRTy} {ρ : EnvIR Γ} {σ : EnvC Γ} (m : IRMem Γ A),
    SameEnv Γ ρ σ → Same A (EnvIR.get m ρ) (EnvC.get m σ)
  | _ :: _, (_, _), (_, _), .here, h => h.1
  | _ :: _, (_, _), (_, _), .there m, h => SameEnv.get m h.2

/-! ## The loops -/

theorem natFoldLoop_same {A : IRTy} {s : Nat → A.denote → A.denote}
    {t : Nat → A.denoteC → Counted A.denoteC}
    (h : ∀ k a b c, Same A a b → Same A (s k a) (t k b c).2) : ∀ r k a b c,
    Same A a b → Same A (natFoldLoop s r k a) (natFoldLoopC t r k b c).2
  | 0, _, _, _, _, hab => hab
  | r + 1, k, a, b, c, hab => natFoldLoop_same h r (k + 1) _ _ _ (h k a b (c + 1) hab)

theorem natFoldFunHost_same {A B : IRTy} {ε : Type} {z : A.denote → B.denote} {z' : A.denoteC → Counted B.denoteC}
    {s : Nat → (A.denote → B.denote) → A.denote → B.denote}
    {body : A.denoteC × (A.denoteC → Counted B.denoteC) × Nat × ε → Counted B.denoteC} {ρ : ε}
    (hz : Same (.arr A B) z z')
    (h : ∀ k f g, Same (.arr A B) f g → Same (.arr A B) (s k f) (fun x => body (x, g, k, ρ))) :
    ∀ n, Same (.arr A B) (natFoldFunHost z s n) (natFoldFunHostC (fun _ => z') body ρ n)
  | 0 => hz
  | k + 1 => fun x y c hxy => h k _ _ (natFoldFunHost_same hz h k) x y (c + 1) hxy

theorem listFoldLoop_same {A B : IRTy} {f : A.denote → List A.denote → B.denote → B.denote}
    {g : A.denoteC → List A.denoteC → B.denoteC → Counted B.denoteC}
    (h : ∀ a b l m x y c, Same A a b → SameList (Same A) l m → Same B x y → Same B (f a l x) (g b m y c).2) :
    ∀ l m, SameList (Same A) l m → ∀ l' m' x y c,
      (∀ x y c, Same B x y → Same B (listFoldLoop f l' x) (listFoldLoopC g m' y c).2) → Same B x y →
      Same B (listFoldLoop f (revSuffixes l l') x) (listFoldLoopC g (revSuffixes m m') y c).2
  | [], [], _, _, _, x, y, c, hk, hxy => hk x y c hxy
  | a :: l, b :: m, hl, l', m', x, y, c, hk, hxy =>
      listFoldLoop_same h l m hl.2 ((a, l) :: l') ((b, m) :: m') x y c
        (fun x y c hxy => hk _ _ _ (h a b l m x y (c + 1) hl.1 hl.2 hxy)) hxy
  | [], _ :: _, hl, _, _, _, _, _, _, _ => hl.elim
  | _ :: _, [], hl, _, _, _, _, _, _, _ => hl.elim

theorem listFoldFunHost_same {A B C : IRTy} {ε : Type} {z : B.denote → C.denote}
    {z' : B.denoteC → Counted C.denoteC}
    {f : A.denote → List A.denote → (B.denote → C.denote) → B.denote → C.denote}
    {body : B.denoteC × (B.denoteC → Counted C.denoteC) × List A.denoteC × A.denoteC × ε → Counted C.denoteC}
    {ρ : ε} (hz : Same (.arr B C) z z')
    (h : ∀ a b l m p q, Same A a b → SameList (Same A) l m → Same (.arr B C) p q →
      Same (.arr B C) (f a l p) (fun x => body (x, q, m, b, ρ))) :
    ∀ l m, SameList (Same A) l m → Same (.arr B C) (listFoldFunHost z f l) (listFoldFunHostC z' body ρ m)
  | [], [], _ => hz
  | a :: l, b :: m, hl => fun x y c hxy =>
      h a b l m _ _ hl.1 hl.2 (listFoldFunHost_same hz h l m hl.2) x y (c + 1) hxy
  | [], _ :: _, hl => hl.elim
  | _ :: _, [], hl => hl.elim

theorem unwind_same {A : IRTy} : ∀ (ks : List (A.denote → A.denote)) (js : List (A.denoteC → Counted A.denoteC)),
    SameList (Same (.arr A A)) ks js → ∀ v w c, Same A v w → Same A (unwind ks v) (unwindC js w c).2
  | [], [], _, _, _, _, hv => hv
  | _ :: ks, _ :: js, h, v, w, c, hv => unwind_same ks js h.2 _ _ _ (h.1 v w (c + 1) hv)
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim

theorem resume_same {A : IRTy} : ∀ (o : FoldStep A.denote) (p : FoldStepC A.denoteC), Same A.step o p →
    ∀ v w c, Same A v w → Same A (resume o v) (resumeC p w c).2
  | .inl _, .inl _, h, _, _, _, _ => h
  | .inr (.inl _), .inr (.inl _), _, _, _, _, hv => hv
  | .inr (.inr _), .inr (.inr _), h, v, w, c, hv => h v w c hv
  | .inl _, .inr _, h, _, _, _, _ => h.elim
  | .inr _, .inl _, h, _, _, _, _ => h.elim
  | .inr (.inl _), .inr (.inr _), h, _, _, _, _ => h.elim
  | .inr (.inr _), .inr (.inl _), h, _, _, _, _ => h.elim

section
variable {B : IRTy} {z : Unit → B.denote} {z' : Counted B.denoteC}
  {s : Nat → FoldStep B.denote} {t : Nat → Counted (FoldStepC B.denoteC)}

theorem resumeLoop_same (h : ∀ k c, Same B.step (s k) (t k c).2) : ∀ r k v w c, Same B v w →
    Same B (resumeLoop s r k v) (resumeLoopC t r k w c).2
  | 0, _, _, _, _, hv => hv
  | r + 1, k, v, w, c, hv =>
      resumeLoop_same h r (k + 1) _ _ _ (resume_same _ _ (h k (c + 1)) v w _ hv)

theorem natFoldStopTwice_same (hz : ∀ c, Same B (z ()) (z' c).2) (h : ∀ k c, Same B.step (s k) (t k c).2) :
    ∀ n up c, Same B (natFoldStopTwice z s n up) (natFoldStopTwiceC z' t n up c).2
  | 0, up, c => resumeLoop_same h up 0 _ _ _ (hz c)
  | k + 1, up, c => by
      have hk := h k (c + 1)
      simp only [natFoldStopTwice, natFoldStopTwiceC]
      generalize s k = o at hk
      generalize t k (c + 1) = p at hk
      obtain ⟨c', p⟩ := p
      cases o <;> cases p
      · exact resumeLoop_same h up (k + 1) _ _ _ hk
      · exact hk.elim
      · exact hk.elim
      · exact natFoldStopTwice_same hz h k (up + 1) c'

theorem natFoldStopLoop_same (hz : ∀ c, Same B (z ()) (z' c).2) (h : ∀ k c, Same B.step (s k) (t k c).2) :
    ∀ n room ks js c, SameList (Same (.arr B B)) ks js →
      Same B (natFoldStopLoop z s n room ks) (natFoldStopLoopC z' t n room js c).2
  | 0, _, ks, js, c, hks => unwind_same ks js hks _ _ _ (hz c)
  | k + 1, room, ks, js, c, hks => by
      have hk := h k (c + 1)
      simp only [natFoldStopLoop, natFoldStopLoopC]
      generalize s k = o at hk
      generalize t k (c + 1) = p at hk
      obtain ⟨c', p⟩ := p
      match o, p, hk with
      | .inl _, .inl _, hk => exact unwind_same ks js hks _ _ _ hk
      | .inr (.inl _), .inr (.inl _), _ => exact natFoldStopLoop_same hz h k room ks js c' hks
      | .inr (.inr f), .inr (.inr g), hk =>
          cases room with
          | zero => exact unwind_same ks js hks _ _ _ (natFoldStopTwice_same hz h k 1 c')
          | succ room => exact natFoldStopLoop_same hz h k room (f :: ks) (g :: js) c' ⟨hk, hks⟩
      | .inl _, .inr _, hk => exact hk.elim
      | .inr _, .inl _, hk => exact hk.elim
      | .inr (.inl _), .inr (.inr _), hk => exact hk.elim
      | .inr (.inr _), .inr (.inl _), hk => exact hk.elim
end

theorem listFoldStopLoop_same {A B : IRTy} {z : Unit → B.denote} {z' : Counted B.denoteC}
    {f : A.denote → List A.denote → FoldStep B.denote}
    {g : A.denoteC → List A.denoteC → Counted (FoldStepC B.denoteC)}
    (hz : ∀ c, Same B (z ()) (z' c).2)
    (h : ∀ a b l m c, Same A a b → SameList (Same A) l m → Same B.step (f a l) (g b m c).2) :
    ∀ l m ks js c, SameList (Same A) l m → SameList (Same (.arr B B)) ks js →
      Same B (listFoldStopLoop z f l ks) (listFoldStopLoopC z' g m js c).2
  | [], [], ks, js, c, _, hks => unwind_same ks js hks _ _ _ (hz c)
  | a :: l, b :: m, ks, js, c, hl, hks => by
      have hk := h a b l m (c + 1) hl.1 hl.2
      simp only [listFoldStopLoop, listFoldStopLoopC]
      generalize f a l = o at hk
      generalize g b m (c + 1) = p at hk
      obtain ⟨c', p⟩ := p
      match o, p, hk with
      | .inl _, .inl _, hk => exact unwind_same ks js hks _ _ _ hk
      | .inr (.inl _), .inr (.inl _), _ => exact listFoldStopLoop_same hz h l m ks js c' hl.2 hks
      | .inr (.inr f'), .inr (.inr g'), hk =>
          exact listFoldStopLoop_same hz h l m (f' :: ks) (g' :: js) c' hl.2 ⟨hk, hks⟩
      | .inl _, .inr _, hk => exact hk.elim
      | .inr _, .inl _, hk => exact hk.elim
      | .inr (.inl _), .inr (.inr _), hk => exact hk.elim
      | .inr (.inr _), .inr (.inl _), hk => exact hk.elim
  | [], _ :: _, _, _, _, hl, _ => hl.elim
  | _ :: _, [], _, _, _, hl, _ => hl.elim

theorem natPowLoopC_eq : ∀ fuel a n c, (natPowLoopC fuel a n c).2 = natPowLoop fuel a n
  | 0, _, _, _ => rfl
  | fuel + 1, a, n, c => by
      simp only [natPowLoopC, natPowLoop]
      split
      · rfl
      · have ih := natPowLoopC_eq fuel a (n / 2) c
        split <;> simp only [ih]

theorem NatOp.evalSteps_eq (o : NatOp) (a b c : Nat) : (o.evalSteps a b c).2 = o.eval a b := by
  cases o <;> first | rfl | exact natPowLoopC_eq _ _ _ _

/-! ## The program -/

theorem IRExpr.evalSteps_same {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) {ρ : EnvIR Γ} {σ : EnvC Γ} (c : Nat)
    (h : SameEnv Γ ρ σ) : Same A (e.eval ρ) (e.evalSteps σ c).2 := by
  induction e generalizing c with
  | var m => exact h.get m
  | unitLit | nil => trivial
  | bLit _ | nLit _ => rfl
  | succ e ih => exact congrArg Nat.succ (ih c h)
  | natOp o a b iha ihb =>
      refine Eq.trans ?_ (NatOp.evalSteps_eq o _ _ _).symm
      show o.eval _ _ = o.eval _ _
      rw [show _ = _ from iha c h, show _ = _ from ihb _ h]
  | ite b t e ihb iht ihe =>
      have hb : b.eval ρ = (b.evalSteps σ c).2 := ihb c h
      simp only [eval, evalSteps, hb]
      split
      · exact iht _ h
      · exact ihe _ h
  | natCase z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.evalSteps σ c).2 := ihn c h
      simp only [eval, evalSteps, hn]
      generalize n.evalSteps σ c = p
      obtain ⟨c, _ | k⟩ := p
      · exact ihz _ h
      · exact ihs _ ⟨rfl, h⟩
  | natFold z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.evalSteps σ (z.evalSteps σ c).1).2 := ihn _ h
      simp only [eval, evalSteps, hn]
      exact natFoldLoop_same (fun k a b c hab => ihs (ρ := (a, k, ρ)) (σ := (b, k, σ)) c ⟨hab, rfl, h⟩)
        _ _ _ _ _ (ihz c h)
  | natFoldFun z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.evalSteps σ (z.evalSteps σ c).1).2 := ihn _ h
      simp only [eval, evalSteps, hn]
      exact natFoldFunHost_same (ihz c h) (fun k f g hfg x y c hxy =>
        ihs (ρ := (x, f, k, ρ)) (σ := (y, g, k, σ)) c ⟨hxy, hfg, rfl, h⟩) _
  | pair a b iha ihb | cons a b iha ihb => exact ⟨iha c h, ihb _ h⟩
  | fst p ih => exact (ih c h).1
  | snd p ih => exact (ih c h).2
  | inl a ih | inr a ih => exact ih c h
  | sumCase u v s ihu ihv ihs =>
      have hs := ihs c h
      simp only [eval, evalSteps]
      generalize s.eval ρ = a at hs
      generalize s.evalSteps σ c = p at hs
      obtain ⟨c, b | b⟩ := p <;> cases a
      · exact ihu _ ⟨hs, h⟩
      · exact hs.elim
      · exact hs.elim
      · exact ihv _ ⟨hs, h⟩
  | listCase z f xs ihz ihf ihxs =>
      have hs := ihxs c h
      simp only [eval, evalSteps]
      generalize xs.eval ρ = a at hs
      generalize xs.evalSteps σ c = p at hs
      obtain ⟨c, _ | ⟨b, m⟩⟩ := p <;> cases a
      · exact ihz _ h
      · exact hs.elim
      · exact hs.elim
      · exact ihf _ ⟨hs.2, hs.1, h⟩
  | listFold z f xs ihz ihf ihxs =>
      exact listFoldLoop_same (fun a b l m x y c hab hl hxy => ihf (ρ := (x, l, a, ρ)) (σ := (y, m, b, σ)) c
        ⟨hxy, hl, hab, h⟩) _ _ (ihxs _ h) [] [] _ _ _ (fun _ _ _ hxy => hxy) (ihz c h)
  | listFoldFun z f xs ihz ihf ihxs =>
      exact listFoldFunHost_same (ihz c h) (fun a b l m p q hab hl hpq x y c hxy =>
        ihf (ρ := (x, p, l, a, ρ)) (σ := (y, q, m, b, σ)) c ⟨hxy, hpq, hl, hab, h⟩) _ _ (ihxs _ h)
  | natFoldStop z s n ihz ihs ihn =>
      have hn : n.eval ρ = (n.evalSteps σ c).2 := ihn c h
      simp only [eval, evalSteps, hn]
      exact natFoldStopLoop_same (fun c => ihz c h) (fun k c => ihs (ρ := (k, ρ)) (σ := (k, σ)) c ⟨rfl, h⟩)
        _ _ _ _ _ trivial
  | listFoldStop z f xs ihz ihf ihxs =>
      exact listFoldStopLoop_same (fun c => ihz c h) (fun a b l m c hab hl =>
        ihf (ρ := (l, a, ρ)) (σ := (m, b, σ)) c ⟨hl, hab, h⟩) _ _ _ _ _ (ihxs c h) trivial
  | lam body ih => exact fun x y c hxy => ih c ⟨hxy, h⟩
  | app f u ihf ihu => exact ihf c h _ _ _ (ihu _ h)
  | letIn e body ihe ihb => exact ihb _ ⟨ihe c h, h⟩

/-! ## The arguments and the result -/

theorem DataTy.toCounted_same : ∀ (D : DataTy) (v : HostTy D), Same D.toIR v (D.toCounted v)
  | .unit, _ => trivial
  | .bool, _ | .nat, _ => rfl
  | .pair A B, (a, b) => ⟨A.toCounted_same a, B.toCounted_same b⟩
  | .sum A _, .inl a => A.toCounted_same a
  | .sum _ B, .inr b => B.toCounted_same b
  | .list A, l => go A l
where
  go (A : DataTy) : ∀ l : List (HostTy A), SameList (Same A.toIR) l (l.map A.toCounted)
    | [] => trivial
    | a :: l => ⟨A.toCounted_same a, go A l⟩

theorem DataTy.ofCounted_same : ∀ (D : DataTy) (v : HostTy D) (w : D.toIR.denoteC),
    Same D.toIR v w → D.ofCounted w = v
  | .unit, _, _, _ => rfl
  | .bool, _, _, h | .nat, _, _, h => h.symm
  | .pair A B, (a, b), (a', b'), h =>
      congr (congrArg Prod.mk (A.ofCounted_same a a' h.1)) (B.ofCounted_same b b' h.2)
  | .sum A _, .inl a, .inl b, h => congrArg Sum.inl (A.ofCounted_same a b h)
  | .sum _ B, .inr a, .inr b, h => congrArg Sum.inr (B.ofCounted_same a b h)
  | .sum _ _, .inl _, .inr _, h => h.elim
  | .sum _ _, .inr _, .inl _, h => h.elim
  | .list A, l, m, h => go A l m h
where
  go (A : DataTy) : ∀ (l : List (HostTy A)) (m : List A.toIR.denoteC), SameList (Same A.toIR) l m →
      m.map A.ofCounted = l
    | [], [], _ => rfl
    | a :: l, b :: m, h => congr (congrArg List.cons (A.ofCounted_same a b h.1)) (go A l m h.2)
    | [], _ :: _, h => h.elim
    | _ :: _, [], h => h.elim

theorem evalArgsC_same : ∀ (ins : List DataTy) (out : DataTy) f g (vals : HostArgs ins) (c : Nat),
    Same (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR) f g →
    (evalArgsC ins out g vals c).2 = evalArgs ins out f vals
  | [], out, f, g, (), _, h => out.ofCounted_same f g h
  | D :: rest, out, f, _, (x, xs), c, h =>
      evalArgsC_same rest out (f x) _ xs _ (h x _ (c + 1) (D.toCounted_same x))

/-- **The result that comes with the count is the program's own** (ADR-33). -/
theorem IRExpr.runSteps_eq (es : ExportSig) (e : IRExpr [] es.toIRTy) (vals : HostArgs es.inputs) :
    (e.runSteps es vals).2 = evalArgs es.inputs es.output (e.eval ()) vals :=
  evalArgsC_same es.inputs es.output _ _ vals _ (e.evalSteps_same (ρ := ()) (σ := ()) 0 trivial)

end Feijoa.Extract
