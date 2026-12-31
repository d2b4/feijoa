import Feijoa.Extract.CoreIR.Demand
import Feijoa.Extract.CoreIR.Sound

namespace Feijoa.Extract

/-! # `optDemand` keeps the value of every expression

The proof does not look at the sets of used variables. They only choose the place of a value, and an expression has the
same value at any place, because evaluating it has no effects. -/

def Skip.env {Γ Γ' : List IRTy} : Skip Γ Γ' → EnvIR Γ → EnvIR Γ'
  | .stay, σ => σ
  | .next w, (_, σ) => w.env σ

/-- In the environment `δ` of the new program, each variable stands for its value in `σ`. -/
def Places.Ok {Γ Δ : List IRTy} : Places Γ Δ → EnvIR Γ → EnvIR Δ → Prop
  | .nil, _, _ => True
  | .here m ρ, (a, σ), δ => EnvIR.get m δ = a ∧ ρ.Ok σ δ
  | .wait e _ w _ _ ρ, (a, σ), δ => e.eval (w.env σ) = a ∧ ρ.Ok σ δ
  | .copy e ρ, (a, σ), δ => e.eval δ = a ∧ ρ.Ok σ δ
  | .absent ρ, (_, σ), δ => ρ.Ok σ δ

/-- `c` is what `k` makes of the value `a`. -/
def Then.Is {Γ : List IRTy} {A C : IRTy} : Then Γ A C → EnvIR Γ → A.denote → C.denote → Prop
  | .done, _, a, c => c = a
  | .fst k, σ, a, c => k.Is σ a.1 c
  | .snd k, σ, a, c => k.Is σ a.2 c
  | .arg x w k, σ, a, c => k.Is σ (a (x.eval (w.env σ))) c
  | .stop r, σ, a, c => resume c (EnvIR.get r σ) = a

namespace Places

theorem Ok.shift {Γ Δ : List IRTy} {X : IRTy} (x : X.denote) {ρ : Places Γ Δ} {σ : EnvIR Γ} {δ : EnvIR Δ}
    (h : ρ.Ok σ δ) : (ρ.shift (X := X)).Ok σ (x, δ) := by
  induction ρ with
  | nil => trivial
  | absent ρ ih => exact ih h
  | copy e ρ ih => exact ⟨(IRExpr.eval_weaken1 e x _).trans h.1, ih h.2⟩
  | _ => exact ⟨h.1, by first | exact (‹∀ {σ : EnvIR _} {δ : EnvIR _}, _› h.2) | (rename_i ih; exact ih h.2)⟩

theorem Ok.lift {Γ Δ : List IRTy} {X : IRTy} (x : X.denote) {ρ : Places Γ Δ} {σ : EnvIR Γ} {δ : EnvIR Δ}
    (h : ρ.Ok σ δ) : (ρ.lift (X := X)).Ok (x, σ) (x, δ) := ⟨rfl, h.shift x⟩

theorem id_ok : ∀ {Γ : List IRTy} (σ : EnvIR Γ), (id (Γ := Γ)).Ok σ σ
  | [], _ => trivial
  | _ :: _, (x, σ) => (id_ok σ).lift x

theorem Ok.tail {Γ Δ : List IRTy} {X : IRTy} {ρ : Places (X :: Γ) Δ} {x : X.denote} {σ : EnvIR Γ} {δ : EnvIR Δ}
    (h : ρ.Ok (x, σ) δ) : ρ.tail.Ok σ δ := by
  cases ρ with
  | absent ρ => exact h
  | _ => exact h.2

theorem Ok.drop {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') {ρ : Places Γ Δ} {σ : EnvIR Γ} {δ : EnvIR Δ}
    (h : ρ.Ok σ δ) : (ρ.drop w).Ok (w.env σ) δ := by
  induction w with
  | stay => exact h
  | next w ih => exact ih h.tail

/-- A variable stands for its value. -/
def Found.Ok {Δ : List IRTy} {A : IRTy} (a : A.denote) (δ : EnvIR Δ) : Found Δ A → Prop
  | .here m => EnvIR.get m δ = a
  | .wait e _ ρ => ∃ σ, ρ.Ok σ δ ∧ e.eval σ = a
  | .copy e => e.eval δ = a
  | .absent => True

theorem Ok.find {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Γ A) {ρ : Places Γ Δ} {σ : EnvIR Γ} {δ : EnvIR Δ}
    (h : ρ.Ok σ δ) : (ρ.find m).Ok (EnvIR.get m σ) δ := by
  induction m with
  | here =>
      cases ρ with
      | here => exact h.1
      | wait e u w us su ρ => exact ⟨_, h.2.drop w, h.1⟩
      | copy => exact h.1
      | absent => trivial
  | there m ih => cases ρ <;> exact ih h.tail

theorem Ok.give {Γ Δ : List IRTy} {A : IRTy} (r : IRMem Γ A) {m : IRMem Δ A} {ρ : Places Γ Δ} {σ : EnvIR Γ}
    {δ : EnvIR Δ} (h : ρ.Ok σ δ) (hm : EnvIR.get m δ = EnvIR.get r σ) : (ρ.give r m).Ok σ δ := by
  induction r with
  | here => cases ρ <;> first | exact h | exact ⟨hm, h⟩
  | there r ih =>
      cases ρ with
      | absent ρ => exact ih h hm
      | _ => exact ⟨h.1, ih h.2 hm⟩

/-- The places are right after the value got its own. -/
def Pick.Ok {Γ Δ : List IRTy} (σ : EnvIR Γ) (δ : EnvIR Δ) : Pick Γ Δ → Prop
  | .val e _ ρ' ρ => ∃ σ', ρ'.Ok σ' δ ∧ ρ.Ok σ (e.eval σ', δ)
  | .small e ρ => ρ.Ok σ (e.eval δ, δ)
  | .fn e _ ρ' ρ => ∃ σ', ρ'.Ok σ' δ ∧ ρ.Ok σ (fun _ => e.eval σ', δ)

theorem Pick.Ok.map {Γ Γ₂ Δ : List IRTy} {f : {Y : IRTy} → Places Γ (Y :: Δ) → Places Γ₂ (Y :: Δ)} {σ : EnvIR Γ}
    {σ₂ : EnvIR Γ₂} {δ : EnvIR Δ} (hf : ∀ {Y : IRTy} {ρ : Places Γ (Y :: Δ)} {y : Y.denote}, ρ.Ok σ (y, δ) → (f ρ).Ok σ₂ (y, δ))
    {p : Pick Γ Δ} (h : p.Ok σ δ) : (p.map f).Ok σ₂ δ := by
  cases p with
  | small e ρ => exact hf h
  | val e u ρ' ρ => obtain ⟨σ', h1, h2⟩ := h; exact ⟨σ', h1, hf h2⟩
  | fn e u ρ' ρ => obtain ⟨σ', h1, h2⟩ := h; exact ⟨σ', h1, hf h2⟩

theorem Ok.pick {Γ Δ : List IRTy} (now : Bool) {ρ : Places Γ Δ} :
    ∀ {i : Nat} {σ : EnvIR Γ} {δ : EnvIR Δ} {p : Pick Γ Δ}, ρ.Ok σ δ → ρ.pick now i = some p → p.Ok σ δ := by
  induction ρ with
  | nil => intro i σ δ p _ hp; cases i <;> cases hp
  | here m ρ ih =>
      intro i σ δ p h hp
      cases i with
      | zero => cases hp
      | succ i =>
          obtain ⟨a, σ⟩ := σ; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact (ih h.2 hq).map (f := Places.here (.there m)) (σ₂ := (a, σ)) (by intro _ _ _ hy; exact ⟨h.1, hy⟩)
  | wait e u w us su ρ ih =>
      intro i σ δ p h hp
      cases i with
      | zero =>
          cases now <;> cases hp
          · exact ⟨_, h.2.drop w, h.1, h.2.shift _⟩
          · exact ⟨_, h.2.drop w, h.1, h.2.shift _⟩
      | succ i =>
          obtain ⟨a, σ⟩ := σ; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact (ih h.2 hq).map (f := Places.wait e u w us su) (σ₂ := (a, σ)) (by intro _ _ _ hy; exact ⟨h.1, hy⟩)
  | copy e ρ ih =>
      intro i σ δ p h hp
      cases i with
      | zero => cases hp; exact ⟨h.1, h.2.shift _⟩
      | succ i =>
          obtain ⟨a, σ⟩ := σ; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact (ih h.2 hq).map (f := Places.copy e.weaken1) (σ₂ := (a, σ))
            (by intro _ _ y hy; exact ⟨(IRExpr.eval_weaken1 e y _).trans h.1, hy⟩)
  | absent ρ ih =>
      intro i σ δ p h hp
      cases i with
      | zero => cases hp
      | succ i =>
          obtain ⟨a, σ⟩ := σ; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact (ih h hq).map (f := Places.absent) (σ₂ := (a, σ)) (by intro _ _ _ hy; exact hy)

theorem optBind_some {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : optBind o f = some b) :
    ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem optMap_some {α β : Type} {o : Option α} {f : α → β} {b : β} (h : optMap f o = some b) :
    ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

theorem Ok.small? {Γ Δ : List IRTy} {A : IRTy} {ρ : Places Γ Δ} {σ : EnvIR Γ} {δ : EnvIR Δ} (h : ρ.Ok σ δ) :
    ∀ (n : Nat) {e : IRExpr Γ A} {e' : IRExpr Δ A}, e.small? ρ n = some e' → e'.eval δ = e.eval σ := by
  intro n
  induction n generalizing A with
  | zero =>
      intro e e' he
      cases e <;> try (cases he; first | rfl | done)
      case var m =>
        have hm := h.find m
        unfold IRExpr.small? at he
        split at he
        · next hf => rw [hf] at hm; cases he; exact hm
        · cases he
  | succ n ih =>
      intro e e' he
      cases e with
      | var m =>
        have hm := h.find m
        unfold IRExpr.small? at he
        split at he
        · next hf => rw [hf] at hm; cases he; exact hm
        · cases he
      | succ e => obtain ⟨v, hv, rfl⟩ := optMap_some he; exact congrArg Nat.succ (ih hv)
      | fst e => obtain ⟨v, hv, rfl⟩ := optMap_some he; exact congrArg Prod.fst (ih hv)
      | snd e => obtain ⟨v, hv, rfl⟩ := optMap_some he; exact congrArg Prod.snd (ih hv)
      | inl e => obtain ⟨v, hv, rfl⟩ := optMap_some he; exact congrArg Sum.inl (ih hv)
      | inr e => obtain ⟨v, hv, rfl⟩ := optMap_some he; exact congrArg Sum.inr (ih hv)
      | natOp o a b =>
          obtain ⟨a', ha, he⟩ := optBind_some he; obtain ⟨b', hb, rfl⟩ := optMap_some he
          simp only [IRExpr.eval, ih ha, ih hb]
      | pair a b =>
          obtain ⟨a', ha, he⟩ := optBind_some he; obtain ⟨b', hb, rfl⟩ := optMap_some he
          simp only [IRExpr.eval, ih ha, ih hb]
      | cons a b =>
          obtain ⟨a', ha, he⟩ := optBind_some he; obtain ⟨b', hb, rfl⟩ := optMap_some he
          simp only [IRExpr.eval, ih ha, ih hb]
      | _ => cases he <;> rfl

theorem var?_some {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A} {m : IRMem Γ A} (h : e.var? = some m) : e = .var m := by
  cases e <;> cases h
  rfl

theorem Ok.bind {Γ Γ' Δ : List IRTy} {A : IRTy} {ρ : Places Γ Δ} {σ : EnvIR Γ} {δ : EnvIR Δ} (h : ρ.Ok σ δ)
    (e : IRExpr Γ' A) (u : Uses) (w : Skip Γ Γ') : (ρ.bind e u w).Ok (e.eval (w.env σ), σ) δ := by
  unfold Places.bind
  split
  · next he =>
      obtain ⟨m, hm, hf⟩ := optMap_some he
      have := (h.drop w).find m
      rw [hf] at this; rw [var?_some hm]; exact ⟨this, h⟩
  · next he =>
      obtain ⟨m, hm, hf⟩ := optMap_some he
      have := (h.drop w).find m
      rw [hf] at this; rw [var?_some hm]; exact ⟨this, h⟩
  · split
    · next he => exact ⟨(h.drop w).small? 2 he, h⟩
    · exact ⟨rfl, h⟩

end Places

namespace Then

theorem Is.under {Γ : List IRTy} {A C X : IRTy} {k : Then Γ A C} (x : X.denote) {σ : EnvIR Γ} {a : A.denote}
    {c : C.denote} (h : k.under.Is (x, σ) a c) : k.Is σ a c := by
  induction k with
  | done => exact h
  | fst k ih => exact ih h
  | snd k ih => exact ih h
  | arg y w k ih => exact ih h
  | stop r => exact h

theorem close_is {Γ Δ : List IRTy} {A C : IRTy} (k : Then Γ A C) {σ : EnvIR Γ} {δ : EnvIR Δ} :
    ∀ {e : IRExpr Δ A} {e' : IRExpr Δ C}, k.close e = some e' → k.Is σ (e.eval δ) (e'.eval δ) := by
  induction k with
  | done => intro e e' h; cases h; rfl
  | fst k ih => intro e e' h; exact ih h
  | snd k ih => intro e e' h; exact ih h
  | arg => intro e e' h; cases h
  | stop => intro e e' h; cases h

theorem stop?_is {Γ : List IRTy} {A C : IRTy} (k : Then Γ A C) {s : Stop Γ A C} (hs : k.stop? = some s) {σ : EnvIR Γ}
    {a : A.denote} {v : s.B.denote} {c : s.B.step.denote} (hv : s.k.Is σ a v) (hc : resume c (EnvIR.get s.r σ) = v) :
    k.Is σ a (s.eq ▸ c) := by
  induction k with
  | done => cases hs
  | arg => cases hs
  | stop r => cases hs; cases hv; exact hc
  | fst k ih =>
      unfold stop? at hs
      split at hs
      · next h => cases hs; exact ih h hv hc
      · cases hs
  | snd k ih =>
      unfold stop? at hs
      split at hs
      · next h => cases hs; exact ih h hv hc
      · cases hs

end Then

theorem eval_cast {Δ : List IRTy} {B C : IRTy} (h : C = B) (e : IRExpr Δ B) (δ : EnvIR Δ) :
    IRExpr.eval (h ▸ e) δ = (h ▸ e.eval δ : C.denote) := by cases h; rfl

/-- What `go` returns has the value that it should have. -/
def Rec.Ok (go : Rec) : Prop :=
  ∀ {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses} {e : IRExpr Γ A} {k : Then Γ A C} {e' : IRExpr Δ C}
    {σ : EnvIR Γ} {δ : EnvIR Δ}, go ρ u e k = some e' → ρ.Ok σ δ → k.Is σ (e.eval σ) (e'.eval δ)

theorem Rec.Ok.done {go : Rec} (hgo : Rec.Ok go) {Γ Δ : List IRTy} {A : IRTy} {ρ : Places Γ Δ} {u : Uses} {e : IRExpr Γ A}
    {e' : IRExpr Δ A} (h : go ρ u e .done = some e') {σ : EnvIR Γ} {δ : EnvIR Δ} (hρ : ρ.Ok σ δ) :
    e'.eval δ = e.eval σ := hgo h hρ

theorem IRExpr.eval_listFoldFun? {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ B)
    (c : IRExpr (B :: .list A :: A :: Γ) B) (xs : IRExpr Γ (.list A)) (ρ : EnvIR Γ) :
    (listFoldFun? z c xs).eval ρ = (IRExpr.listFold z c xs).eval ρ := by
  unfold listFoldFun?
  split
  · split
    · rename_i h
      rw [lamBody?_some h]; exact listFoldFunHost_eq _ _ _
    · rfl
  · rfl

theorem IRExpr.eval_build {go : Rec} (hgo : Rec.Ok go) {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses}
    (e : IRExpr Γ A) {k : Then Γ A C} {e' : IRExpr Δ C} {σ : EnvIR Γ} {δ : EnvIR Δ} (h : e.build go ρ u k = some e')
    (hρ : ρ.Ok σ δ) : k.Is σ (e.eval σ) (e'.eval δ) := by
  have cl {v : IRExpr Δ A} (hc : k.close v = some e') (hv : v.eval δ = e.eval σ) : k.Is σ (e.eval σ) (e'.eval δ) :=
    hv ▸ k.close_is hc
  cases e with
  | var m =>
      have hm := hρ.find m
      unfold build at h; dsimp only at h
      split at h
      · next hf => rw [hf] at hm; exact cl h hm
      · next hf => rw [hf] at hm; exact cl h hm
      · next hf =>
          rw [hf] at hm
          obtain ⟨σ', h1, h2⟩ := hm
          obtain ⟨v, hv, h⟩ := Places.optBind_some h
          exact cl h ((hgo.done hv h1).trans h2)
      · cases h
  | unitLit => exact cl h rfl
  | bLit b => exact cl h rfl
  | nLit n => exact cl h rfl
  | nil => exact cl h rfl
  | succ e => obtain ⟨v, hv, h⟩ := Places.optBind_some h; exact cl h (congrArg Nat.succ (hgo.done hv hρ))
  | inl e => obtain ⟨v, hv, h⟩ := Places.optBind_some h; exact cl h (congrArg Sum.inl (hgo.done hv hρ))
  | inr e => obtain ⟨v, hv, h⟩ := Places.optBind_some h; exact cl h (congrArg Sum.inr (hgo.done hv hρ))
  | fst e => obtain ⟨v, hv, h⟩ := Places.optBind_some h; exact cl h (congrArg Prod.fst (hgo.done hv hρ))
  | snd e => obtain ⟨v, hv, h⟩ := Places.optBind_some h; exact cl h (congrArg Prod.snd (hgo.done hv hρ))
  | natOp o a b =>
      obtain ⟨a', ha, h⟩ := Places.optBind_some h; obtain ⟨b', hb, h⟩ := Places.optBind_some h
      exact cl h (by simp only [eval, hgo.done ha hρ, hgo.done hb hρ])
  | cons a b =>
      obtain ⟨a', ha, h⟩ := Places.optBind_some h; obtain ⟨b', hb, h⟩ := Places.optBind_some h
      exact cl h (by simp only [eval, hgo.done ha hρ, hgo.done hb hρ])
  | pair a b =>
      obtain ⟨a', ha, h⟩ := Places.optBind_some h; obtain ⟨b', hb, h⟩ := Places.optBind_some h
      exact cl h (by simp only [eval, hgo.done ha hρ, hgo.done hb hρ])
  | app a b =>
      obtain ⟨a', ha, h⟩ := Places.optBind_some h; obtain ⟨b', hb, h⟩ := Places.optBind_some h
      exact cl h (by simp only [eval, hgo.done ha hρ, hgo.done hb hρ])
  | ite c t f =>
      obtain ⟨c', hc, h⟩ := Places.optBind_some h; obtain ⟨t', ht, h⟩ := Places.optBind_some h; obtain ⟨f', hf, h⟩ := Places.optBind_some h
      cases h
      simp only [eval, hgo.done hc hρ]
      cases c.eval σ with
      | true => exact hgo ht hρ
      | false => exact hgo hf hρ
  | natCase z s n =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      cases h
      simp only [eval, hgo.done hn hρ]
      cases n.eval σ with
      | zero => exact hgo hz hρ
      | succ i => exact (hgo hs (hρ.lift (X := .nat) i)).under (X := .nat) i
  | sumCase l r s =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      cases h
      simp only [eval, hgo.done hn hρ]
      cases s.eval σ with
      | inl i => exact (hgo hz (hρ.lift i)).under i
      | inr i => exact (hgo hs (hρ.lift i)).under i
  | listCase z c xs =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      cases h
      simp only [eval, hgo.done hn hρ]
      cases xs.eval σ with
      | nil => exact hgo hz hρ
      | cons hd tl =>
          exact ((hgo hs ((hρ.lift hd).lift (X := .list _) tl)).under (X := .list _) tl).under hd
  | natFold z s n =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      split at h
      · obtain ⟨s', hs, h⟩ := Places.optBind_some h
        refine cl h ?_
        simp only [eval, natFoldStopHost_eq, hgo.done hz hρ, hgo.done hn hρ]
        congr 1; funext i ih
        exact hgo hs (show Places.Ok (.absent (ρ.lift (X := .nat))) (ih, i, σ) (i, δ) from hρ.lift (X := .nat) i)
      · obtain ⟨s', hs, h⟩ := Places.optBind_some h
        refine cl h ?_
        simp only [eval, hgo.done hz hρ, hgo.done hn hρ]
        congr 1; funext i ih
        exact hgo.done hs ((hρ.lift (X := .nat) i).lift ih)
  | listFold z c xs =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      split at h
      · obtain ⟨s', hs, h⟩ := Places.optBind_some h
        refine cl h ?_
        simp only [eval, listFoldStopHost_eq, hgo.done hz hρ, hgo.done hn hρ]
        congr 1; funext hd tl ih
        exact hgo hs (show Places.Ok (.absent ((ρ.lift (X := _)).lift (X := .list _))) (ih, tl, hd, σ) (tl, hd, δ) from
          (hρ.lift hd).lift (X := .list _) tl)
      · obtain ⟨s', hs, h⟩ := Places.optBind_some h
        refine cl h ?_
        rw [eval_listFoldFun?]
        simp only [eval, hgo.done hz hρ, hgo.done hn hρ]
        congr 1; funext hd tl ih
        exact hgo.done hs (((hρ.lift hd).lift (X := .list _) tl).lift ih)
  | natFoldFun z s n =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      refine cl h ?_
      simp only [eval, hgo.done hz hρ, hgo.done hn hρ]
      congr 1; funext i ih a
      exact hgo.done hs (((hρ.lift (X := .nat) i).lift (X := .arr _ _) ih).lift a)
  | listFoldFun z c xs =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      refine cl h ?_
      simp only [eval, hgo.done hz hρ, hgo.done hn hρ]
      congr 1; funext hd tl ih a
      exact hgo.done hs ((((hρ.lift hd).lift (X := .list _) tl).lift (X := .arr _ _) ih).lift a)
  | natFoldStop z s n =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      refine cl h ?_
      simp only [eval, hgo.done hz hρ, hgo.done hn hρ]
      congr 1; funext i
      exact hgo.done hs (hρ.lift (X := .nat) i)
  | listFoldStop z c xs =>
      obtain ⟨z', hz, h⟩ := Places.optBind_some h; obtain ⟨s', hs, h⟩ := Places.optBind_some h; obtain ⟨n', hn, h⟩ := Places.optBind_some h
      refine cl h ?_
      simp only [eval, hgo.done hz hρ, hgo.done hn hρ]
      congr 1; funext hd tl
      exact hgo.done hs ((hρ.lift hd).lift (X := .list _) tl)
  | lam b =>
      obtain ⟨b', hb, h⟩ := Places.optBind_some h
      exact cl h (funext fun x => hgo.done hb (hρ.lift x))
  | letIn a b =>
      obtain ⟨a', ha, h⟩ := Places.optBind_some h; obtain ⟨b', hb, h⟩ := Places.optBind_some h
      cases h
      simp only [eval, hgo.done ha hρ]
      exact (hgo hb (hρ.lift _)).under _

theorem IRExpr.eval_goOn {go : Rec} (hgo : Rec.Ok go) {Γ Δ : List IRTy} {A B : IRTy} {ρ : Places Γ Δ} {u : Uses}
    (e : IRExpr Γ A) (r : IRMem Γ B) {k : Then Γ A B} {e' : IRExpr Δ B.step} {σ : EnvIR Γ} {δ : EnvIR Δ}
    (h : e.goOn go ρ u r k = some e') (hρ : ρ.Ok σ δ) : k.Is σ (e.eval σ) (resume (e'.eval δ) (EnvIR.get r σ)) := by
  obtain ⟨v, hv, h⟩ := Places.optBind_some h
  have := hgo hv ((hρ.shift (EnvIR.get r σ)).give r rfl)
  split at h
  · cases h; exact this
  · cases h; exact this

theorem IRExpr.eval_settle {go : Rec} (hgo : Rec.Ok go) {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses}
    (e : IRExpr Γ A) {k : Then Γ A C} {e' : IRExpr Δ C} {σ : EnvIR Γ} {δ : EnvIR Δ} (h : e.settle go ρ u k = some e')
    (hρ : ρ.Ok σ δ) : k.Is σ (e.eval σ) (e'.eval δ) := by
  unfold settle at h
  split at h
  · exact e.eval_build hgo h hρ
  · split at h
    · cases h
    · next hp =>
        obtain ⟨σ', h1, h2⟩ := hρ.pick _ hp
        obtain ⟨v, hv, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
        cases h
        simp only [eval, hgo.done hv h1]; exact hgo hb h2
    · next v ρ₂ hp =>
        obtain ⟨b, hb, h⟩ := Places.optBind_some h
        cases h
        exact hgo (e' := b) hb (show ρ₂.Ok σ (v.eval δ, δ) from hρ.pick _ hp)
    · next hp =>
        obtain ⟨σ', h1, h2⟩ := hρ.pick _ hp
        obtain ⟨v, hv, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
        cases h
        have := funext fun x : Unit => hgo.done hv (h1.shift (X := .unit) x)
        simp only [eval]
        refine hgo hb ?_
        exact this ▸ h2

theorem IRExpr.eval_node {go : Rec} (hgo : Rec.Ok go) {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses}
    (e : IRExpr Γ A) {k : Then Γ A C} {e' : IRExpr Δ C} {σ : EnvIR Γ} {δ : EnvIR Δ} (h : e.node go ρ u k = some e')
    (hρ : ρ.Ok σ δ) : k.Is σ (e.eval σ) (e'.eval δ) := by
  unfold node at h
  split at h
  · exact e.eval_settle hgo h hρ
  · next hs =>
      split at h
      · split at h
        · exact e.eval_settle hgo h hρ
        · obtain ⟨v, hv, rfl⟩ := Places.optMap_some h
          rw [eval_cast (by assumption)]
          exact k.stop?_is hs (e.eval_goOn hgo _ hv hρ) rfl
      · obtain ⟨v, hv, rfl⟩ := Places.optMap_some h
        rw [eval_cast (by assumption)]
        exact k.stop?_is hs (hgo hv hρ) rfl

theorem IRExpr.place_ok (n : Nat) : Rec.Ok (IRExpr.place n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
      intro Γ Δ A C ρ u e k e' σ δ h hρ
      change IRExpr.place (n + 1) ρ u e k = _ at h
      unfold place at h
      split at h
      · exact (ih h (hρ.bind _ _ _)).under _
      · exact ih (k := .fst k) h hρ
      · exact ih (k := .snd k) h hρ
      · have := ih h hρ; exact this
      · have := ih h hρ; exact this
      · exact (ih h (hρ.bind _ _ _)).under _
      · split at h
        · exact IRExpr.eval_node ih _ h hρ
        · exact ih (k := .arg _ .stay _) h hρ
      · exact IRExpr.eval_node ih _ h hρ

/-- `optDemand` keeps the value of every expression. -/
theorem IRExpr.eval_optDemand {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (ρ : EnvIR Γ) :
    e.optDemand.eval ρ = e.eval ρ := by
  unfold optDemand
  split
  · next h => exact place_ok _ h (Places.id_ok ρ)
  · rfl

end Feijoa.Extract
