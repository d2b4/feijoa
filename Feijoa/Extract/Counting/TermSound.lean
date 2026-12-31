import Feijoa.Extract.Counting.TermDefs
import Feijoa.Extract.Residualize.ExtRel

/-!
# A generated term has the value of its program (ADR-33)

`FjExpr.quote_value`: when the functions of `lib/` that `e` calls and the definitions that it names have the
values that they should, the core term `e.quote` has the type of `e` and the value `e.eval`.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Types and contexts -/

theorem IRTy.toTy_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : IRTy), (A.toTy (d := d) (n := n)).tsubst γ = A.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toTy, Ty.tsubst, toTy_tsubst γ A, toTy_tsubst (TSub.lift γ) B]
  | .arr A B => by simp [toTy, Ty.tsubst, toTy_tsubst γ A, toTy_tsubst (TSub.lift γ) B]
  | .sum A B => by simp [toTy, Ty.tsubst, toTy_tsubst γ A, toTy_tsubst γ B]
  | .list A => by simp [toTy, Ty.tsubst, toTy_tsubst γ A]

theorem IRTy.toTy_tren {d m n : Nat} (r : TRen m n) :
    ∀ (A : IRTy), (A.toTy (d := d) (n := n)).tren r = A.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toTy, Ty.tren, toTy_tren r A, toTy_tren (TRen.lift r) B]
  | .arr A B => by simp [toTy, Ty.tren, toTy_tren r A, toTy_tren (TRen.lift r) B]
  | .sum A B => by simp [toTy, Ty.tren, toTy_tren r A, toTy_tren r B]
  | .list A => by simp [toTy, Ty.tren, toTy_tren r A]

theorem IRTy.toTy_tshift {d n : Nat} (A : IRTy) : (A.toTy (d := d) (n := n)).tshift = A.toTy :=
  A.toTy_tren _

theorem IRTy.toTy_tsubst1 {d n : Nat} (A : IRTy) (t : Tm d n) :
    (A.toTy (d := d) (n := n + 1)).tsubst1 t = A.toTy :=
  A.toTy_tsubst _

theorem IRTy.toTy_wf {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (hΓ : CtxWf S Φ Γ) :
    ∀ (A : IRTy), TyWf S Φ Γ A.toTy
  | .unit => .unit hΓ
  | .bool => .bool hΓ
  | .nat => .nat hΓ
  | .pair A B => .sigma (A.toTy_wf hΓ) (B.toTy_wf (.snoc hΓ (A.toTy_wf hΓ)))
  | .arr A B => .pi (A.toTy_wf hΓ) (B.toTy_wf (.snoc hΓ (A.toTy_wf hΓ)))
  | .sum A B => .sum (A.toTy_wf hΓ) (B.toTy_wf hΓ)
  | .list A => .list (A.toTy_wf hΓ)

theorem DataTy.toIR_toTy {d n : Nat} : ∀ (D : DataTy), (D.toIR.toTy (d := d) (n := n)) = D.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [IRTy.toTy, DataTy.toTy, toIR_toTy A, toIR_toTy B]
  | .sum A B => by simp [IRTy.toTy, DataTy.toTy, toIR_toTy A, toIR_toTy B]
  | .list A => by simp [IRTy.toTy, DataTy.toTy, toIR_toTy A]

/-- The core context of a list of simple types. -/
def ctxOf : (Γ : List IRTy) → Ctx 0 Γ.length
  | [] => .nil
  | A :: Γ => .snoc (ctxOf Γ) A.toTy

theorem ctxOf_wf {S : Sig} : ∀ (Γ : List IRTy), CtxWf S [] (ctxOf Γ)
  | [] => .nil
  | A :: Γ => .snoc (ctxOf_wf Γ) (A.toTy_wf (ctxOf_wf Γ))

theorem IRMem.lookup : ∀ {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A), (ctxOf Γ).lookup m.toFin = A.toTy
  | _ :: _, _, .here => IRTy.toTy_tshift _
  | _ :: Γ, _, .there m => by
      show ((ctxOf Γ).lookup m.toFin).tshift = _
      rw [m.lookup, IRTy.toTy_tshift]

/-! ## The value of a closed term -/

/-- A list of terms, with the values of its items. -/
def ListValue (S : Sig) {α : Type} (A : Ty 0 0) (P : Tm 0 0 → α → Prop) : Tm 0 0 → List α → Prop
  | t, [] => TmEq S [] .nil t .nil (.list A)
  | t, x :: xs => ∃ h r : Tm 0 0, TmEq S [] .nil t (.cons h r) (.list A) ∧ P h x ∧ ListValue S A P r xs

/-- The closed term `t` has the value `v`. A function has the value of a function when it takes each
    argument that has a value to a result that has the value of the result. -/
def Value (S : Sig) : (A : IRTy) → Tm 0 0 → A.denote → Prop
  | .unit, t, _ => HasType S [] .nil t .unit
  | .bool, t, b => TmEq S [] .nil t (DataTy.reify .bool b) .bool
  | .nat, t, n => TmEq S [] .nil t (reifyNat n) .nat
  | .pair A B, t, v => HasType S [] .nil t (IRTy.pair A B).toTy ∧ Value S A (.fst t) v.1 ∧ Value S B (.snd t) v.2
  | .sum A B, t, .inl a => ∃ u, TmEq S [] .nil t (.inl u) (IRTy.sum A B).toTy ∧ Value S A u a
  | .sum A B, t, .inr b => ∃ u, TmEq S [] .nil t (.inr u) (IRTy.sum A B).toTy ∧ Value S B u b
  | .list A, t, xs => ListValue S A.toTy (Value S A) t xs
  | .arr A B, t, f => HasType S [] .nil t (IRTy.arr A B).toTy ∧ ∀ u a, Value S A u a → Value S B (.app t u) (f a)

variable {S : Sig}

theorem Value.hasType (hSig : SigWf S) : ∀ {A : IRTy} {t : Tm 0 0} {v : A.denote}, Value S A t v →
    HasType S [] .nil t A.toTy
  | .unit, _, _, h => h
  | .bool, _, _, h => (h.hasTypes hSig).1
  | .nat, _, _, h => (h.hasTypes hSig).1
  | .pair _ _, _, _, h => h.1
  | .sum _ _, _, .inl _, ⟨_, h, _⟩ => (h.hasTypes hSig).1
  | .sum _ _, _, .inr _, ⟨_, h, _⟩ => (h.hasTypes hSig).1
  | .list _, _, [], h => (TmEq.hasTypes hSig h).1
  | .list _, _, _ :: _, ⟨_, _, h, _⟩ => (TmEq.hasTypes hSig h).1
  | .arr _ _, _, _, h => h.1

/-- Equal terms have the same values. -/
theorem Value.expand (hSig : SigWf S) : ∀ {A : IRTy} {t u : Tm 0 0} {v : A.denote},
    TmEq S [] .nil t u A.toTy → Value S A u v → Value S A t v
  | .unit, _, _, _, h, _ => (h.hasTypes hSig).1
  | .bool, _, _, _, h, hv => h.trans hv
  | .nat, _, _, _, h, hv => h.trans hv
  | .pair A B, _, _, _, h, hv =>
      ⟨(h.hasTypes hSig).1, Value.expand hSig (.fst_cong h) hv.2.1,
        Value.expand hSig (by have := TmEq.snd_cong h; rwa [IRTy.toTy_tsubst1] at this) hv.2.2⟩
  | .sum _ _, _, _, .inl _, h, ⟨u, hu, hv⟩ => ⟨u, h.trans hu, hv⟩
  | .sum _ _, _, _, .inr _, h, ⟨u, hu, hv⟩ => ⟨u, h.trans hu, hv⟩
  | .list _, _, _, [], h, hv => TmEq.trans h hv
  | .list _, _, _, _ :: _, h, ⟨a, r, hu, hv⟩ => ⟨a, r, TmEq.trans h hu, hv⟩
  | .arr A B, _, _, _, h, hv =>
      ⟨(h.hasTypes hSig).1, fun w a hw => Value.expand hSig
        (by have := TmEq.app_cong h (.refl (hw.hasType hSig)); rwa [IRTy.toTy_tsubst1] at this) (hv.2 w a hw)⟩

/-- The values of the variables. -/
def EnvValue (S : Sig) : (Γ : List IRTy) → TSub 0 0 Γ.length → EnvIR Γ → Prop
  | [], _, _ => True
  | A :: Γ, γ, ρ => Value S A (γ 0) ρ.1 ∧ EnvValue S Γ (TSub.tail γ) ρ.2

theorem EnvValue.get : ∀ {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) {γ : TSub 0 0 Γ.length} {ρ : EnvIR Γ},
    EnvValue S Γ γ ρ → Value S A (γ m.toFin) (EnvIR.get m ρ)
  | _ :: _, _, .here, _, _, h => h.1
  | _ :: _, _, .there m, _, _, h => EnvValue.get m h.2

theorem EnvValue.cons {Γ : List IRTy} {A : IRTy} {γ : TSub 0 0 Γ.length} {ρ : EnvIR Γ} {t : Tm 0 0}
    {v : A.denote} (ht : Value S A t v) (h : EnvValue S Γ γ ρ) :
    EnvValue S (A :: Γ) (TSub.cons t γ) (v, ρ) := ⟨ht, h⟩

theorem EnvValue.subValid (hSig : SigWf S) : ∀ {Γ : List IRTy} {γ : TSub 0 0 Γ.length} {ρ : EnvIR Γ},
    EnvValue S Γ γ ρ → SubValid S [] .nil (ctxOf Γ) γ
  | [], _, _, _ => fun x => x.elim0
  | A :: Γ, γ, ρ, h => fun x => by
      refine Fin.cases ?_ (fun j => ?_) x
      · show HasType S [] .nil (γ 0) (A.toTy.tshift.tsubst γ)
        rw [IRTy.toTy_tshift, IRTy.toTy_tsubst]; exact h.1.hasType hSig
      · have := h.2.subValid hSig j
        show HasType S [] .nil (γ j.succ) (((ctxOf Γ).lookup j).tshift.tsubst γ)
        rw [ty_tshift_tsubst_tail]; exact this

/-! ## The core term of a program has its value -/

theorem IRTy.toCode_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : IRTy), (A.toCode (d := d) (n := n)).tsubst γ = A.toCode
  | .unit | .bool | .nat => rfl
  | .pair A B => by simp [toCode, Tm.tsubst, toCode_tsubst γ A, toCode_tsubst (TSub.lift γ) B]
  | .arr A B => by simp [toCode, Tm.tsubst, toCode_tsubst γ A, toCode_tsubst (TSub.lift γ) B]
  | .sum A B => by simp [toCode, Tm.tsubst, toCode_tsubst γ A, toCode_tsubst γ B]
  | .list A => by simp [toCode, Tm.tsubst, toCode_tsubst γ A]

theorem StepLib.quote_tsubst (N : StepNames) {m n : Nat} (γ : TSub 0 m n) {A : IRTy} (l : StepLib A) :
    (l.quote N (d := 0) (n := n)).tsubst γ = l.quote N := by
  cases l <;> simp [quote, Tm.tsubst, IRTy.toCode_tsubst]

/-- The definitions that `e` names have the values that they should. -/
def FjExpr.Good (S : Sig) (N : StepNames) : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → Prop
  | _, A, .lib l => Value S A (l.quote N) l.eval
  | _, A, .named i e => Value S A (.const (N.named i)) (e.eval ())
  | _, _, .var _ | _, _, .unitLit | _, _, .bLit _ | _, _, .nLit _ | _, _, .nil => True
  | _, _, .succ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e | _, _, .lam e => e.Good S N
  | _, _, .pair a b | _, _, .cons a b | _, _, .app a b => a.Good S N ∧ b.Good S N
  | _, _, .ite a b c | _, _, .natRec a b c | _, _, .sumRec a b c | _, _, .listRec a b c =>
      a.Good S N ∧ b.Good S N ∧ c.Good S N

theorem value_ann (hSig : SigWf S) {A : IRTy} {t : Tm 0 0} {v : A.denote} (h : Value S A t v) :
    Value S A (.ann t A.toTy) v :=
  h.expand hSig (.ann_beta (A.toTy_wf .nil) (h.hasType hSig))

theorem closed_hasType {A : IRTy} {t : Tm 0 0} (h : HasType S [] .nil t A.toTy) (Γ : List IRTy) :
    HasType S [] (ctxOf Γ) (t.tsubst fun x => x.elim0) A.toTy := by
  have := h.tsubst (ctxOf_wf Γ) (γ := fun x => x.elim0) fun x => x.elim0
  rwa [IRTy.toTy_tsubst] at this

theorem withType_hasType {Γ : List IRTy} {A : IRTy} {b : Bool} {t : Tm 0 Γ.length}
    (h : HasType S [] (ctxOf Γ) t A.toTy) : HasType S [] (ctxOf Γ) (t.withType b A) A.toTy := by
  unfold Tm.withType
  split
  · exact .ann (A.toTy_wf (ctxOf_wf Γ)) h
  · exact h

theorem value_withType (hSig : SigWf S) {A : IRTy} {b : Bool} {n : Nat} {t : Tm 0 n} {γ : TSub 0 0 n}
    {v : A.denote} (h : Value S A (t.tsubst γ) v) : Value S A ((t.withType b A).tsubst γ) v := by
  unfold Tm.withType
  split
  · have := value_ann hSig h
    rwa [← IRTy.toTy_tsubst γ] at this
  · exact h

theorem FjExpr.quote_hasType (hSig : SigWf S) (N : StepNames) : ∀ {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A),
    e.Good S N → HasType S [] (ctxOf Γ) (e.quote N) A.toTy
  | Γ, _, .var m, _ => m.lookup ▸ .var (ctxOf_wf Γ) m.toFin
  | Γ, _, .lib l, h => by
      have := closed_hasType (h.hasType hSig) Γ
      rwa [StepLib.quote_tsubst] at this
  | Γ, _, .named i e, h => closed_hasType (t := .const (N.named i)) (Value.hasType hSig h) Γ
  | Γ, _, .unitLit, _ => .tt (ctxOf_wf Γ)
  | Γ, _, .bLit true, _ => .true (ctxOf_wf Γ)
  | Γ, _, .bLit false, _ => .false (ctxOf_wf Γ)
  | Γ, _, .nLit n, _ => .natLit n (ctxOf_wf Γ)
  | _, _, .succ e, h => .succ (e.quote_hasType hSig N h)
  | Γ, .pair A B, .pair a b, h =>
      .pair (A.toTy_wf (ctxOf_wf Γ)) (B.toTy_wf (ctxOf_wf (A :: Γ))) (a.quote_hasType hSig N h.1)
        (by rw [IRTy.toTy_tsubst1]; exact b.quote_hasType hSig N h.2)
  | Γ, _, .fst p, h => .fst (withType_hasType (p.quote_hasType hSig N h))
  | Γ, _, .snd p, h => by
      have := HasType.snd (withType_hasType (b := p.needsType) (p.quote_hasType hSig N h))
      rwa [IRTy.toTy_tsubst1] at this
  | Γ, .sum A B, .inl a, h =>
      .ann (IRTy.toTy_wf (ctxOf_wf Γ) (.sum A B))
        (.inl (A.toTy_wf (ctxOf_wf Γ)) (B.toTy_wf (ctxOf_wf Γ)) (a.quote_hasType hSig N h))
  | Γ, .sum A B, .inr b, h =>
      .ann (IRTy.toTy_wf (ctxOf_wf Γ) (.sum A B))
        (.inr (A.toTy_wf (ctxOf_wf Γ)) (B.toTy_wf (ctxOf_wf Γ)) (b.quote_hasType hSig N h))
  | Γ, .list A, .nil, _ => .ann (IRTy.toTy_wf (ctxOf_wf Γ) (.list A)) (.nil (A.toTy_wf (ctxOf_wf Γ)))
  | _, _, .cons a b, h => .cons (a.quote_hasType hSig N h.1) (b.quote_hasType hSig N h.2)
  | Γ, .arr A B, .lam e, h => .lam (A.toTy_wf (ctxOf_wf Γ)) (e.quote_hasType hSig N h)
  | _, B, .app f u, h => by
      have := HasType.app (withType_hasType (b := f.needsType) (f.quote_hasType hSig N h.1)) (u.quote_hasType hSig N h.2)
      rwa [IRTy.toTy_tsubst1] at this
  | Γ, A, .ite c t e, h => by
      have := HasType.boolRec (C := A.toTy) (A.toTy_wf (ctxOf_wf (.bool :: Γ))) (c.quote_hasType hSig N h.1)
        (by rw [IRTy.toTy_tsubst1]; exact t.quote_hasType hSig N h.2.1)
        (by rw [IRTy.toTy_tsubst1]; exact e.quote_hasType hSig N h.2.2)
      rwa [IRTy.toTy_tsubst1] at this
  | Γ, A, .natRec z s n, h => by
      have := HasType.natRec (C := A.toTy) (A.toTy_wf (ctxOf_wf (.nat :: Γ)))
        (by rw [IRTy.toTy_tsubst1]; exact z.quote_hasType hSig N h.1)
        (by rw [IRTy.toTy_tsubst]; exact s.quote_hasType hSig N h.2.1)
        (n.quote_hasType hSig N h.2.2)
      rwa [IRTy.toTy_tsubst1] at this
  | Γ, C, .sumRec (A := A) (B := B) u v s, h => by
      have := HasType.sumRec (C := C.toTy) (A.toTy_wf (ctxOf_wf Γ)) (B.toTy_wf (ctxOf_wf Γ))
        (C.toTy_wf (ctxOf_wf (.sum A B :: Γ)))
        (by rw [IRTy.toTy_tsubst]; exact u.quote_hasType hSig N h.1)
        (by rw [IRTy.toTy_tsubst]; exact v.quote_hasType hSig N h.2.1)
        (s.quote_hasType hSig N h.2.2)
      rwa [IRTy.toTy_tsubst1] at this
  | Γ, B, .listRec (A := A) z f xs, h => by
      have := HasType.listRec (C := B.toTy) (A.toTy_wf (ctxOf_wf Γ)) (B.toTy_wf (ctxOf_wf (.list A :: Γ)))
        (by rw [IRTy.toTy_tsubst1]; exact z.quote_hasType hSig N h.1)
        (by
          rw [IRTy.toTy_tsubst, IRTy.toTy_tren, IRTy.toTy_tshift]
          exact f.quote_hasType hSig N h.2.1)
        (withType_hasType (b := xs.needsType) (xs.quote_hasType hSig N h.2.2))
      rwa [IRTy.toTy_tsubst1] at this

theorem lift_valid {Γ : List IRTy} {A : IRTy} {n : Nat} {Δ : Ctx 0 n} {γ : TSub 0 n Γ.length}
    (hΔ : CtxWf S [] Δ) (hγ : SubValid S [] Δ (ctxOf Γ) γ) :
    SubValid S [] (.snoc Δ A.toTy) (ctxOf (A :: Γ)) (TSub.lift γ) := by
  have := hγ.lift hΔ A.toTy (by rw [IRTy.toTy_tsubst]; exact A.toTy_wf hΔ)
  rwa [IRTy.toTy_tsubst] at this

theorem value_natRec (hSig : SigWf S) {A : IRTy} {z : Tm 0 0} {s : Tm 0 2} {vz : A.denote}
    {f : Nat → A.denote → A.denote} (hz : Value S A z vz)
    (hs : HasType S [] (.snoc (.snoc .nil .nat) A.toTy) s A.toTy)
    (step : ∀ k u v ih, Value S .nat u k → Value S A ih v → Value S A (s.tsubst2 u ih) (f k v)) :
    ∀ k w, Value S .nat w k → Value S A (.natRec A.toTy z s w) (natRecS vz f k) := by
  have hC : TyWf S [] (.snoc .nil .nat) (A.toTy (d := 0) (n := 1)) := A.toTy_wf (.snoc .nil (.nat .nil))
  have hz' : HasType S [] .nil z (A.toTy.tsubst1 .zero) := by rw [IRTy.toTy_tsubst1]; exact hz.hasType hSig
  have hs' : HasType S [] (.snoc (.snoc .nil .nat) A.toTy) s (A.toTy.tsubst TSub.natStep) := by
    rw [IRTy.toTy_tsubst]; exact hs
  have cong : ∀ {w w' : Tm 0 0}, TmEq S [] .nil w w' .nat →
      TmEq S [] .nil (.natRec A.toTy z s w) (.natRec A.toTy z s w') A.toTy := fun h => by
    have := TmEq.natRec_cong hC (.refl hC) (.refl hz') (.refl hs') h
    rwa [IRTy.toTy_tsubst1] at this
  intro k
  induction k with
  | zero =>
      intro w hw
      have h0 := TmEq.natRec_zero hC hz' hs'
      rw [IRTy.toTy_tsubst1] at h0
      exact hz.expand hSig ((cong hw).trans h0)
  | succ k ih =>
      intro w hw
      have hk : Value S .nat (reifyNat k) k := .refl (reifyNat_hasType k)
      have h1 := TmEq.natRec_succ hC hz' hs' (reifyNat_hasType k)
      rw [IRTy.toTy_tsubst1] at h1
      exact (step k _ _ _ hk (ih _ hk)).expand hSig ((cong hw).trans h1)

theorem value_listRec (hSig : SigWf S) {A B : IRTy} {z : Tm 0 0} {s : Tm 0 3} {vz : B.denote}
    {f : A.denote → List A.denote → B.denote → B.denote} (hz : Value S B z vz)
    (hs : HasType S [] (.snoc (.snoc (.snoc .nil A.toTy) (IRTy.list A).toTy) B.toTy) s B.toTy)
    (step : ∀ x h xs t v ih, Value S A h x → Value S (.list A) t xs → Value S B ih v →
      Value S B (s.tsubst3 h t ih) (f x xs v)) :
    ∀ xs w, Value S (.list A) w xs → Value S B (.listRec B.toTy z s w) (listRecS vz f xs) := by
  have hA : TyWf S [] .nil (A.toTy (d := 0) (n := 0)) := A.toTy_wf .nil
  have hC : TyWf S [] (.snoc .nil (.list A.toTy)) (B.toTy (d := 0) (n := 1)) :=
    B.toTy_wf (.snoc .nil (.list hA))
  have hz' : HasType S [] .nil z (B.toTy.tsubst1 .nil) := by rw [IRTy.toTy_tsubst1]; exact hz.hasType hSig
  have hs' : HasType S [] (.snoc (.snoc (.snoc .nil A.toTy) (.list A.toTy.tshift)) (B.toTy.tren TRen.listMotive)) s
      (B.toTy.tsubst TSub.listStep) := by
    rw [IRTy.toTy_tsubst, IRTy.toTy_tren, IRTy.toTy_tshift]; exact hs
  have cong : ∀ {w w' : Tm 0 0}, TmEq S [] .nil w w' (.list A.toTy) →
      TmEq S [] .nil (.listRec B.toTy z s w) (.listRec B.toTy z s w') B.toTy := fun h => by
    have := TmEq.listRec_cong hA hC (.refl hC) (.refl hz') (.refl hs') h
    rwa [IRTy.toTy_tsubst1] at this
  intro xs
  induction xs with
  | nil =>
      intro w hw
      have h0 := TmEq.listRec_nil hA hC hz' hs'
      rw [IRTy.toTy_tsubst1] at h0
      exact hz.expand hSig ((cong hw).trans h0)
  | cons x xs ih =>
      intro w ⟨h, t, hw, hh, ht⟩
      have h1 := TmEq.listRec_cons hA hC hz' hs' (hh.hasType hSig) (Value.hasType (A := .list A) hSig ht)
      rw [IRTy.toTy_tsubst1] at h1
      exact (step x h xs t _ _ hh ht (ih _ ht)).expand hSig ((cong hw).trans h1)

/-- **The core term of a program has the value that the program computes.** -/
theorem FjExpr.quote_value (hSig : SigWf S) (N : StepNames) : ∀ {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A),
    e.Good S N → ∀ {γ : TSub 0 0 Γ.length} {ρ : EnvIR Γ}, EnvValue S Γ γ ρ →
      Value S A ((e.quote N).tsubst γ) (e.eval ρ)
  | _, _, .var m, _, _, _, hρ => hρ.get m
  | _, _, .lib l, h, γ, _, _ => by
      show Value S _ ((l.quote N).tsubst γ) _
      rw [StepLib.quote_tsubst]; exact h
  | _, _, .named i e, h, _, _, _ => h
  | _, _, .unitLit, _, _, _, _ => .tt .nil
  | _, _, .bLit true, _, _, _, _ => .refl (.true .nil)
  | _, _, .bLit false, _, _, _, _ => .refl (.false .nil)
  | _, _, .nLit n, _, _, _, _ => natLit_tmEq_reifyNat n
  | _, _, .succ e, h, _, _, hρ => TmEq.succ_cong (e.quote_value hSig N h hρ)
  | _, .pair A B, .pair a b, h, _, _, hρ => by
      have ha := a.quote_value hSig N h.1 hρ
      have hb := b.quote_value hSig N h.2 hρ
      have hB : TyWf S [] (.snoc .nil A.toTy) (B.toTy (d := 0) (n := 1)) := B.toTy_wf (.snoc .nil (A.toTy_wf .nil))
      have hb' := hb.hasType hSig
      rw [← IRTy.toTy_tsubst1 B ((a.quote N).tsubst _)] at hb'
      refine ⟨.pair (A.toTy_wf .nil) hB (ha.hasType hSig) hb', ?_, ?_⟩
      · exact ha.expand hSig (.sigma_fst_beta (A.toTy_wf .nil) hB (ha.hasType hSig) hb')
      · have := TmEq.sigma_snd_beta (A.toTy_wf .nil) hB (ha.hasType hSig) hb'
        rw [IRTy.toTy_tsubst1] at this
        exact hb.expand hSig this
  | _, _, .fst p, h, _, _, hρ => (value_withType hSig (p.quote_value hSig N h hρ)).2.1
  | _, _, .snd p, h, _, _, hρ => (value_withType hSig (p.quote_value hSig N h hρ)).2.2
  | _, .sum A B, .inl a, h, γ, _, hρ => by
      have ha := a.quote_value hSig N h hρ
      have : Value S (.sum A B) (.inl ((a.quote N).tsubst γ)) (.inl (a.eval _)) :=
        ⟨_, .refl (.inl (A.toTy_wf .nil) (B.toTy_wf .nil) (ha.hasType hSig)), ha⟩
      have := value_ann hSig this
      rw [← IRTy.toTy_tsubst γ] at this
      exact this
  | _, .sum A B, .inr b, h, γ, _, hρ => by
      have hb := b.quote_value hSig N h hρ
      have : Value S (.sum A B) (.inr ((b.quote N).tsubst γ)) (.inr (b.eval _)) :=
        ⟨_, .refl (.inr (A.toTy_wf .nil) (B.toTy_wf .nil) (hb.hasType hSig)), hb⟩
      have := value_ann hSig this
      rw [← IRTy.toTy_tsubst γ] at this
      exact this
  | _, .list A, .nil, _, γ, _, _ => by
      have : Value S (.list A) .nil [] := TmEq.refl (.nil (A.toTy_wf .nil))
      have := value_ann hSig this
      rw [← IRTy.toTy_tsubst γ] at this
      exact this
  | _, .list A, .cons a b, h, _, _, hρ => by
      have ha := a.quote_value hSig N h.1 hρ
      have hb := b.quote_value hSig N h.2 hρ
      exact ⟨_, _, .refl (.cons (ha.hasType hSig) (hb.hasType hSig)), ha, hb⟩
  | Γ, .arr A B, .lam e, h, γ, _, hρ => by
      have ht := (e.quote_hasType hSig N h).tsubst (.snoc .nil (A.toTy_wf .nil))
        (lift_valid (A := A) .nil (hρ.subValid hSig))
      rw [IRTy.toTy_tsubst] at ht
      have hl : HasType S [] .nil (.lam A.toTy ((e.quote N).tsubst (TSub.lift γ))) (IRTy.arr A B).toTy :=
        .lam (A.toTy_wf .nil) ht
      show Value S _ (.lam (A.toTy.tsubst γ) _) _
      rw [IRTy.toTy_tsubst]
      refine ⟨hl, fun u a hu => ?_⟩
      have := e.quote_value hSig N h (hρ.cons hu)
      rw [tm_tsubst_cons] at this
      have hβ := TmEq.pi_beta (A.toTy_wf .nil) ht (hu.hasType hSig)
      rw [IRTy.toTy_tsubst1] at hβ
      exact this.expand hSig hβ
  | _, _, .app f u, h, _, _, hρ =>
      (value_withType hSig (f.quote_value hSig N h.1 hρ)).2 _ _ (u.quote_value hSig N h.2 hρ)
  | _, A, .ite c t e, h, γ, ρ, hρ => by
      have hc := c.quote_value hSig N h.1 hρ
      have ht := t.quote_value hSig N h.2.1 hρ
      have he := e.quote_value hSig N h.2.2 hρ
      have hC : TyWf S [] (.snoc .nil .bool) (A.toTy (d := 0) (n := 1)) := A.toTy_wf (.snoc .nil (.bool .nil))
      have ht' := ht.hasType hSig
      have he' := he.hasType hSig
      rw [← IRTy.toTy_tsubst1 A .true] at ht'
      rw [← IRTy.toTy_tsubst1 A .false] at he'
      have cong := TmEq.boolRec_cong (.refl hC) hc (.refl ht') (.refl he')
      have h1 := TmEq.boolRec_true hC ht' he'
      have h2 := TmEq.boolRec_false hC ht' he'
      show Value S A (.boolRec (A.toTy.tsubst _) _ _ _) (if c.eval ρ then _ else _)
      rw [IRTy.toTy_tsubst]
      rw [IRTy.toTy_tsubst1] at cong h1 h2
      cases hv : c.eval ρ <;> rw [hv] at cong
      · exact he.expand hSig (cong.trans h2)
      · exact ht.expand hSig (cong.trans h1)
  | Γ, A, .natRec z s n, h, γ, _, hρ => by
      have hs := (s.quote_hasType hSig N h.2.1).tsubst (.snoc (.snoc .nil (.nat .nil)) (A.toTy_wf (.snoc .nil (.nat .nil))))
        (lift_valid (A := A) (.snoc .nil (.nat .nil)) (lift_valid (A := .nat) .nil (hρ.subValid hSig)))
      rw [IRTy.toTy_tsubst] at hs
      show Value S A (.natRec (A.toTy.tsubst _) _ _ _) _
      rw [IRTy.toTy_tsubst]
      refine value_natRec hSig (z.quote_value hSig N h.1 hρ) hs (fun k u v ih hu hih => ?_) _ _
        (n.quote_value hSig N h.2.2 hρ)
      have := s.quote_value hSig N h.2.1 ((hρ.cons (A := .nat) hu).cons hih)
      rwa [tm_tsubst_cons2] at this
  | Γ, C, .sumRec (A := A) (B := B) u v s, h, γ, ρ, hρ => by
      have hs := s.quote_value hSig N h.2.2 hρ
      have hA : TyWf S [] .nil (A.toTy (d := 0) (n := 0)) := A.toTy_wf .nil
      have hB : TyWf S [] .nil (B.toTy (d := 0) (n := 0)) := B.toTy_wf .nil
      have hC : TyWf S [] (.snoc .nil (.sum A.toTy B.toTy)) (C.toTy (d := 0) (n := 1)) :=
        C.toTy_wf (.snoc .nil (.sum hA hB))
      have hu := (u.quote_hasType hSig N h.1).tsubst (.snoc .nil hA) (lift_valid (A := A) .nil (hρ.subValid hSig))
      have hv := (v.quote_hasType hSig N h.2.1).tsubst (.snoc .nil hB) (lift_valid (A := B) .nil (hρ.subValid hSig))
      rw [IRTy.toTy_tsubst, ← IRTy.toTy_tsubst TSub.inlSub C] at hu
      rw [IRTy.toTy_tsubst, ← IRTy.toTy_tsubst TSub.inrSub C] at hv
      show Value S C (.sumRec (C.toTy.tsubst _) _ _ _) (Sum.casesOn (s.eval ρ) _ _)
      rw [IRTy.toTy_tsubst]
      generalize s.eval ρ = x at hs
      cases x with
      | inl a =>
          obtain ⟨w, hw, ha⟩ := hs
          have cong := TmEq.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hw
          have h1 := TmEq.sumRec_inl hA hB hC hu hv (ha.hasType hSig)
          rw [IRTy.toTy_tsubst1] at cong h1
          have := u.quote_value hSig N h.1 (hρ.cons ha)
          rw [tm_tsubst_cons] at this
          exact this.expand hSig (cong.trans h1)
      | inr b =>
          obtain ⟨w, hw, hb⟩ := hs
          have cong := TmEq.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hw
          have h1 := TmEq.sumRec_inr hA hB hC hu hv (hb.hasType hSig)
          rw [IRTy.toTy_tsubst1] at cong h1
          have := v.quote_value hSig N h.2.1 (hρ.cons hb)
          rw [tm_tsubst_cons] at this
          exact this.expand hSig (cong.trans h1)
  | Γ, B, .listRec (A := A) z f xs, h, γ, _, hρ => by
      have hA : TyWf S [] .nil (A.toTy (d := 0) (n := 0)) := A.toTy_wf .nil
      have c1 : CtxWf S [] (.snoc .nil (A.toTy (d := 0) (n := 0))) := .snoc .nil hA
      have c2 := CtxWf.snoc c1 ((IRTy.list A).toTy_wf c1)
      have hs := (f.quote_hasType hSig N h.2.1).tsubst (.snoc c2 (B.toTy_wf c2))
        (lift_valid (A := B) c2 (lift_valid (A := .list A) c1 (lift_valid (A := A) .nil (hρ.subValid hSig))))
      rw [IRTy.toTy_tsubst] at hs
      show Value S B (.listRec (B.toTy.tsubst _) _ _ _) _
      rw [IRTy.toTy_tsubst]
      refine value_listRec hSig (z.quote_value hSig N h.1 hρ) hs (fun x a l t v ih ha ht hih => ?_) _ _
        (value_withType hSig (xs.quote_value hSig N h.2.2 hρ))
      have := f.quote_value hSig N h.2.1 (((hρ.cons ha).cons (A := .list A) ht).cons hih)
      rwa [tm_tsubst_cons3] at this

end Feijoa.Extract
