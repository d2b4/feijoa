/-! # A small model of evaluation with sharing

For docs/design/shared-evaluation.md. The language has functions, pairs, numbers with recursion, and
definitions that can stay folded. `whnf` substitutes and evaluates an argument at each use, as Feijoa's
`whnfTm` does. `eval` runs a term in an environment of delayed values, each computed at most once.

* `machine_iff`: `eval` answers `r` with some fuel exactly when `whnf` does.
* `machine_mono`: with more fuel, `eval` gives the same answer.

Check it with `lean Model.lean`. It takes about 20 seconds and imports nothing. -/

inductive Tm : Nat → Type where
  | var (i : Fin n) : Tm n
  | const (c : Nat) : Tm n
  | lam (b : Tm (n + 1)) : Tm n
  | app (f a : Tm n) : Tm n
  | pair (a b : Tm n) : Tm n
  | fst (p : Tm n) : Tm n
  | snd (p : Tm n) : Tm n
  | zero : Tm n
  | succ (m : Tm n) : Tm n
  | natRec (z : Tm n) (s : Tm (n + 2)) (m : Tm n) : Tm n

def cons {X : Sort u} (x : X) (σ : Fin k → X) : Fin (k + 1) → X := Fin.cases x σ
@[simp] theorem cons_zero {X : Sort u} (x : X) (σ : Fin k → X) : cons x σ 0 = x := rfl
@[simp] theorem cons_succ {X : Sort u} (x : X) (σ : Fin k → X) (i : Fin k) :
    cons x σ i.succ = σ i := rfl

namespace Tm
def upr (ξ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) := cons 0 fun i => (ξ i).succ
def ren (ξ : Fin m → Fin n) : Tm m → Tm n
  | var i => var (ξ i) | const c => const c | lam b => lam (b.ren (upr ξ))
  | app f a => app (f.ren ξ) (a.ren ξ) | pair a b => pair (a.ren ξ) (b.ren ξ)
  | fst p => fst (p.ren ξ) | snd p => snd (p.ren ξ) | zero => zero | succ m => succ (m.ren ξ)
  | natRec z s m => natRec (z.ren ξ) (s.ren (upr (upr ξ))) (m.ren ξ)
def up (σ : Fin m → Tm n) : Fin (m + 1) → Tm (n + 1) := cons (var 0) fun i => (σ i).ren Fin.succ
def sub (σ : Fin m → Tm n) : Tm m → Tm n
  | var i => σ i | const c => const c | lam b => lam (b.sub (up σ))
  | app f a => app (f.sub σ) (a.sub σ) | pair a b => pair (a.sub σ) (b.sub σ)
  | fst p => fst (p.sub σ) | snd p => snd (p.sub σ) | zero => zero | succ m => succ (m.sub σ)
  | natRec z s m => natRec (z.sub σ) (s.sub (up (up σ))) (m.sub σ)

theorem sub_ren (t : Tm m) (ξ : Fin m → Fin n) (σ : Fin n → Tm k) :
    (t.ren ξ).sub σ = t.sub fun i => σ (ξ i) := by
  have hup : ∀ {m n k} (ξ : Fin m → Fin n) (σ : Fin n → Tm k),
      (fun i => up σ (upr ξ i)) = up fun i => σ (ξ i) := by
    intro m n k ξ σ; funext i; cases i using Fin.cases <;> rfl
  induction t generalizing n k <;> simp_all [ren, sub]
theorem ren_ren (t : Tm m) (ξ : Fin m → Fin n) (ζ : Fin n → Fin k) :
    (t.ren ξ).ren ζ = t.ren fun i => ζ (ξ i) := by
  have hup : ∀ {m n k} (ξ : Fin m → Fin n) (ζ : Fin n → Fin k),
      (fun i => upr ζ (upr ξ i)) = upr fun i => ζ (ξ i) := by
    intro m n k ξ ζ; funext i; cases i using Fin.cases <;> rfl
  induction t generalizing n k <;> simp_all [ren]
theorem ren_sub (t : Tm m) (σ : Fin m → Tm n) (ξ : Fin n → Fin k) :
    (t.sub σ).ren ξ = t.sub fun i => (σ i).ren ξ := by
  have hup : ∀ {m n k} (σ : Fin m → Tm n) (ξ : Fin n → Fin k),
      (fun i => (up σ i).ren (upr ξ)) = up fun i => (σ i).ren ξ := by
    intro m n k σ ξ; funext i
    cases i using Fin.cases <;> simp [up, ren_ren, ren, upr]
  induction t generalizing n k <;> simp_all [ren, sub]
theorem sub_sub (t : Tm m) (σ : Fin m → Tm n) (τ : Fin n → Tm k) :
    (t.sub σ).sub τ = t.sub fun i => (σ i).sub τ := by
  have hup : ∀ {m n k} (σ : Fin m → Tm n) (τ : Fin n → Tm k),
      (fun i => (up σ i).sub (up τ)) = up fun i => (σ i).sub τ := by
    intro m n k σ τ; funext i
    cases i using Fin.cases <;> simp [up, sub, sub_ren, ren_sub]
  induction t generalizing n k <;> simp_all [sub]
theorem sub_var (t : Tm m) : t.sub var = t := by
  have hup : ∀ {m}, up (var : Fin m → Tm m) = var := by
    intro m; funext i; cases i using Fin.cases <;> rfl
  induction t <;> simp_all [sub]
theorem sub_beta (b : Tm (k + 1)) (σ : Fin k → Tm n) (a : Tm n) :
    (b.sub (up σ)).sub (cons a var) = b.sub (cons a σ) := by
  rw [sub_sub]; congr 1; funext i
  cases i using Fin.cases <;> simp [up, sub, sub_ren, sub_var]
theorem sub_beta2 (b : Tm (k + 2)) (σ : Fin k → Tm n) (a c : Tm n) :
    (b.sub (up (up σ))).sub (cons a (cons c var)) = b.sub (cons a (cons c σ)) := by
  rw [sub_sub]; congr 1; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [up, sub_ren, sub_var]
end Tm
open Tm

/-- The definitions: `none` is a postulate. -/
abbrev Defs := Nat → Option (Tm 0)
def nil {X : Sort u} : Fin 0 → X := fun i => i.elim0
theorem sub_nil (t : Tm 0) (σ : Fin 0 → Tm n) : t.sub σ = t.sub nil := by
  congr 1; funext i; exact i.elim0

/-- Call by name with substitution. With `u = false` a definition stays folded. -/
def whnf (D : Defs) : Nat → Bool → Tm n → Option (Tm n)
  | 0, _, _ => none
  | F + 1, u, t => match t with
    | .const c => match u, D c with
      | true, some t => whnf D F true (t.sub nil)
      | _, _ => some (.const c)
    | .app f a => (whnf D F true f).bind fun
      | .lam b => whnf D F u (b.sub (cons a var))
      | g => some (.app g a)
    | .fst p => (whnf D F true p).bind fun
      | .pair a _ => whnf D F u a
      | q => some (.fst q)
    | .snd p => (whnf D F true p).bind fun
      | .pair _ b => whnf D F u b
      | q => some (.snd q)
    | .natRec z s m => (whnf D F true m).bind fun
      | .zero => whnf D F u z
      | .succ m => whnf D F u (s.sub (cons (.natRec z s m) (cons m var)))
      | m => some (.natRec z s m)
    | t => some t

set_option genSizeOf false in
mutual
/-- A value: its parts are delayed. `other` is a stuck term, already read back. -/
inductive Val (n : Nat) : Type where
  | lam {k : Nat} (b : Tm (k + 1)) (ρ : Fin k → Delayed n)
  | pair (a b : Delayed n)
  | zero
  | succ (m : Delayed n)
  | other (t : Tm n)
/-- A term, and its value with definitions folded and unfolded. -/
inductive Delayed (n : Nat) : Type where
  | mk (tm : Tm n) (folded unfolded : Thunk (Option (Val n)))
end

def Delayed.tm : Delayed n → Tm n | .mk t _ _ => t
def Delayed.get : Delayed n → Bool → Option (Val n)
  | .mk _ f _, false => f.get
  | .mk _ _ v, true => v.get
def Val.tm : Val n → Tm n
  | .lam b ρ => .lam (b.sub (up fun i => (ρ i).tm))
  | .pair a b => .pair a.tm b.tm
  | .zero => .zero
  | .succ m => .succ m.tm
  | .other t => t
/-- The unfolded value starts from the folded one, so the two share their work. -/
def Delayed.make (t : Tm n) (folded : Unit → Option (Val n)) (unfold : Nat → Option (Val n)) :
    Delayed n :=
  let f := Thunk.mk folded
  .mk t f (Thunk.mk fun _ => f.get.bind fun
    | .other (.const c) => unfold c
    | v => some v)

mutual
def eval (D : Defs) : Nat → Bool → {k : Nat} → Tm k → (Fin k → Delayed n) → Option (Val n)
  | 0, _, _, _, _ => none
  | G + 1, u, _, t, ρ =>
    let unfold := fun c => eval D G true (.const c : Tm 0) nil
    let delay := fun a => Delayed.make (a.sub fun i => (ρ i).tm) (fun _ => eval D G false a ρ) unfold
    match t with
    | .var i => (ρ i).get u
    | .const c => match u, D c with
      | true, some t => eval D G true t nil
      | _, _ => some (.other (.const c))
    | .lam b => some (.lam b ρ)
    | .pair a b => some (.pair (delay a) (delay b))
    | .zero => some .zero
    | .succ m => some (.succ (delay m))
    | .app f a => (eval D G true f ρ).bind fun
      | .lam b ρ' => eval D G u b (cons (delay a) ρ')
      | v => some (.other (.app v.tm (a.sub fun i => (ρ i).tm)))
    | .fst p => (eval D G true p ρ).bind fun
      | .pair a _ => a.get u
      | v => some (.other (.fst v.tm))
    | .snd p => (eval D G true p ρ).bind fun
      | .pair _ b => b.get u
      | v => some (.other (.snd v.tm))
    | .natRec z s m => evalNat D G u z s ρ (delay m)
/-- The recursion on a delayed number. The recursive result is itself delayed. -/
def evalNat (D : Defs) : Nat → Bool → {k : Nat} → Tm k → Tm (k + 2) → (Fin k → Delayed n) →
    Delayed n → Option (Val n)
  | 0, _, _, _, _, _, _ => none
  | G + 1, u, _, z, s, ρ, d => (d.get true).bind fun
    | .zero => eval D G u z ρ
    | .succ m => eval D G u s (cons
        (Delayed.make (Tm.sub (fun i => (cons m ρ i).tm) (.natRec (z.ren Fin.succ) (s.ren (upr (upr Fin.succ))) (.var 0)))
          (fun _ => evalNat D G false z s ρ m) (fun c => eval D G true (.const c : Tm 0) nil))
        (cons m ρ))
    | v => some (.other (.natRec (z.sub fun i => (ρ i).tm) (s.sub (up (up fun i => (ρ i).tm))) v.tm))
end


/-! ## Proofs -/

/-- More fuel gives the same answer. -/
theorem whnf_mono (D : Defs) : ∀ {F G : Nat} {n : Nat} {u : Bool} {t r : Tm n}, F ≤ G →
    whnf D F u t = some r → whnf D G u t = some r := by
  intro F
  induction F with
  | zero => intro G n u t r _ h; simp [whnf] at h
  | succ F ih =>
    intro G n u t r hle h
    obtain ⟨G, rfl⟩ : ∃ G', G = G' + 1 := ⟨G - 1, by omega⟩
    have hle' : F ≤ G := by omega
    have sub : ∀ {u} {t : Tm n} {x}, whnf D F u t = some x → whnf D G u t = some x := ih hle'
    cases t with
    | const c =>
      simp only [whnf] at h ⊢
      split at h
      · exact sub h
      · exact h
    | app f a =>
      simp only [whnf, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨g, hg, h⟩ := h; refine ⟨g, sub hg, ?_⟩; split at h <;> first | exact sub h | simp_all
    | fst p =>
      simp only [whnf, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨g, hg, h⟩ := h; refine ⟨g, sub hg, ?_⟩; split at h <;> first | exact sub h | simp_all
    | snd p =>
      simp only [whnf, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨g, hg, h⟩ := h; refine ⟨g, sub hg, ?_⟩; split at h <;> first | exact sub h | simp_all
    | natRec z s m =>
      simp only [whnf, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨g, hg, h⟩ := h; refine ⟨g, sub hg, ?_⟩; split at h <;> first | exact sub h | simp_all
    | _ => simpa [whnf] using h

/-- Computing folded and then unfolding a definition is computing unfolded. -/
theorem whnf_unfold (D : Defs) : ∀ {F : Nat} {n : Nat} {t r : Tm n}, whnf D F false t = some r →
    (∀ {G v}, whnf D G true r = some v → (∃ c, r = .const c) → ∃ H, whnf D H true t = some v) ∧
    ((∀ c, r ≠ .const c) → ∃ H, whnf D H true t = some r) := by
  intro F
  induction F with
  | zero => intro n t r h; simp [whnf] at h
  | succ F ih =>
    intro n t r h
    -- One step whose head `m` is computed unfolded, and which goes on with `t'`.
    have step : ∀ {t t' : Tm n}, whnf D F false t' = some r →
        (∀ {H v}, F ≤ H → whnf D H true t' = some v → ∃ H, whnf D H true t = some v) →
        (∀ {G v}, whnf D G true r = some v → (∃ c, r = .const c) → ∃ H, whnf D H true t = some v) ∧
        ((∀ c, r ≠ .const c) → ∃ H, whnf D H true t = some r) := by
      intro t t' h' go
      refine ⟨fun hv hc => ?_, fun hc => ?_⟩
      · obtain ⟨H, hH⟩ := (ih h').1 hv hc
        exact go (Nat.le_max_right H F) (whnf_mono D (Nat.le_max_left H F) hH)
      · obtain ⟨H, hH⟩ := (ih h').2 hc
        exact go (Nat.le_max_right H F) (whnf_mono D (Nat.le_max_left H F) hH)
    have stop : ∀ {t : Tm n}, (∀ c, r ≠ .const c) → whnf D (F + 1) true t = some r →
        (∀ {G v}, whnf D G true r = some v → (∃ c, r = .const c) → ∃ H, whnf D H true t = some v) ∧
        ((∀ c, r ≠ .const c) → ∃ H, whnf D H true t = some r) :=
      fun hc h => ⟨fun _ ⟨c, e⟩ => absurd e (hc c), fun _ => ⟨_, h⟩⟩
    cases t with
    | const c =>
      simp [whnf] at h; subst h
      exact ⟨fun {G v} hv _ => ⟨G, hv⟩, fun hc => absurd rfl (hc c)⟩
    | app f a =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      split at h
      · refine step h fun {H v} hF hv => ⟨H + 1, ?_⟩
        simp [whnf, whnf_mono D hF hg, hv]
      · next hne => cases h; exact stop (by simp) (by simp only [whnf, hg, Option.bind_some] <;> split <;> simp_all)
    | fst p =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      split at h
      · refine step h fun {H v} hF hv => ⟨H + 1, ?_⟩
        simp [whnf, whnf_mono D hF hg, hv]
      · next hne => cases h; exact stop (by simp) (by simp only [whnf, hg, Option.bind_some] <;> split <;> simp_all)
    | snd p =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      split at h
      · refine step h fun {H v} hF hv => ⟨H + 1, ?_⟩
        simp [whnf, whnf_mono D hF hg, hv]
      · next hne => cases h; exact stop (by simp) (by simp only [whnf, hg, Option.bind_some] <;> split <;> simp_all)
    | natRec z s m =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      split at h
      · refine step h fun {H v} hF hv => ⟨H + 1, ?_⟩
        simp [whnf, whnf_mono D hF hg, hv]
      · refine step h fun {H v} hF hv => ⟨H + 1, ?_⟩
        simp [whnf, whnf_mono D hF hg, hv]
      · next hne => cases h; exact stop (by simp) (by simp only [whnf, hg, Option.bind_some] <;> split <;> simp_all)
    | _ => simp only [whnf, Option.some.injEq] at h; subst h; exact stop (by simp) (by simp [whnf])

/-- A term that no rule can use as an introduction. -/
def stuck : Tm n → Bool
  | .lam _ | .pair _ _ | .zero | .succ _ => false
  | _ => true

/-! ### First direction: what the machine answers, substitution answers -/

mutual
/-- A delayed term is right when each value it gives is one that `whnf` gives. -/
inductive Good (D : Defs) : {n : Nat} → Delayed n → Prop where
  | mk {n : Nat} {d : Delayed n} (h : ∀ u v, d.get u = some v → ∃ F, whnf D F u d.tm = some v.tm)
      (hv : ∀ u v, d.get u = some v → GoodV D v) : Good D d
inductive GoodV (D : Defs) : {n : Nat} → Val n → Prop where
  | lam {n k : Nat} {b : Tm (k + 1)} {ρ : Fin k → Delayed n} (h : ∀ i, Good D (ρ i)) :
      GoodV D (.lam b ρ)
  | pair {n : Nat} {a b : Delayed n} (ha : Good D a) (hb : Good D b) : GoodV D (.pair a b)
  | zero {n : Nat} : GoodV D (.zero : Val n)
  | succ {n : Nat} {m : Delayed n} (h : Good D m) : GoodV D (.succ m)
  | other {n : Nat} {t : Tm n} (h : stuck t = true) : GoodV D (.other t)
end

theorem Good.get {D : Defs} {d : Delayed n} (h : Good D d) {u v} (e : d.get u = some v) :
    (∃ F, whnf D F u d.tm = some v.tm) ∧ GoodV D v := by
  cases h with | mk h hv => exact ⟨h u v e, hv u v e⟩

@[simp] theorem make_tm (t : Tm n) (f g) : (Delayed.make t f g).tm = t := rfl
@[simp] theorem make_false (t : Tm n) (f g) : (Delayed.make t f g).get false = f () := rfl
theorem make_true (t : Tm n) (f g) : (Delayed.make t f g).get true =
    (f ()).bind fun | .other (.const c) => g c | v => some v := rfl

theorem good_make {D : Defs} {t : Tm n} {f g}
    (hf : ∀ v, f () = some v → (∃ F, whnf D F false t = some v.tm) ∧ GoodV D v)
    (hg : ∀ c v, g c = some v → (∃ F, whnf D F true (.const c : Tm n) = some v.tm) ∧ GoodV D v) :
    Good D (Delayed.make t f g) := by
  have key : ∀ u v, (Delayed.make t f g).get u = some v →
      (∃ F, whnf D F u t = some v.tm) ∧ GoodV D v := by
    intro u v h
    cases u with
    | false => exact hf v h
    | true =>
      rw [make_true, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, h⟩ := h
      obtain ⟨⟨F, hF⟩, gw⟩ := hf w hw
      split at h
      · obtain ⟨⟨G, hG⟩, gv⟩ := hg _ _ h
        exact ⟨(whnf_unfold D hF).1 hG ⟨_, rfl⟩, gv⟩
      · next hne =>
        cases h
        refine ⟨(whnf_unfold D hF).2 fun c hc => ?_, gw⟩
        cases v <;> simp_all [Val.tm]
  exact .mk (fun u v h => (key u v h).1) (fun u v h => (key u v h).2)

abbrev tms (ρ : Fin k → Delayed n) : Fin k → Tm n := fun i => (ρ i).tm
theorem tms_cons (d : Delayed n) (ρ : Fin k → Delayed n) :
    (fun i => (cons d ρ i).tm) = cons d.tm fun i => (ρ i).tm := by
  funext i; cases i using Fin.cases <;> rfl
theorem good_cons {D : Defs} {d : Delayed n} {ρ : Fin k → Delayed n} (hd : Good D d)
    (h : ∀ i, Good D (ρ i)) : ∀ i, Good D (cons d ρ i) := by
  intro i; cases i using Fin.cases with | zero => exact hd | succ i => exact h i
theorem good_nil {D : Defs} : ∀ i, Good D ((nil : Fin 0 → Delayed n) i) := fun i => i.elim0

/-- The term of the delayed recursive result. -/
theorem rec_tm (z : Tm k) (s : Tm (k + 2)) (m : Delayed n) (ρ : Fin k → Delayed n) :
    Tm.sub (fun i => (cons m ρ i).tm) (.natRec (z.ren Fin.succ) (s.ren (upr (upr Fin.succ))) (.var 0)) =
      .natRec (z.sub fun i => (ρ i).tm) (s.sub (up (up fun i => (ρ i).tm))) m.tm := by
  simp only [sub, sub_ren, cons_zero, cons_succ]
  congr 2; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem machine_sound (D : Defs) : ∀ G : Nat,
    (∀ {n k u} {t : Tm k} {ρ : Fin k → Delayed n} {v}, (∀ i, Good D (ρ i)) →
      eval D G u t ρ = some v → (∃ F, whnf D F u (t.sub fun i => (ρ i).tm) = some v.tm) ∧ GoodV D v) ∧
    (∀ {n k u} {z : Tm k} {s : Tm (k + 2)} {ρ : Fin k → Delayed n} {d : Delayed n} {v},
      (∀ i, Good D (ρ i)) → Good D d → evalNat D G u z s ρ d = some v →
      (∃ F, whnf D F u (.natRec (z.sub fun i => (ρ i).tm) (s.sub (up (up fun i => (ρ i).tm))) d.tm)
        = some v.tm) ∧ GoodV D v) := by
  intro G
  induction G with
  | zero => exact ⟨fun _ h => by simp [eval] at h, fun _ _ h => by simp [evalNat] at h⟩
  | succ G ih =>
    obtain ⟨ihE, ihN⟩ := ih
    have unf : ∀ {n} (c : Nat) (v : Val n), eval D G true (.const c : Tm 0) nil = some v →
        (∃ F, whnf D F true (.const c : Tm n) = some v.tm) ∧ GoodV D v :=
      fun c v h => ihE good_nil h
    have del : ∀ {n k} (a : Tm k) {ρ : Fin k → Delayed n}, (∀ i, Good D (ρ i)) →
        Good D (Delayed.make (a.sub fun i => (ρ i).tm) (fun _ => eval D G false a ρ)
          (fun c => eval D G true (.const c : Tm 0) nil)) :=
      fun a ρ hρ => good_make (fun v h => ihE hρ h) unf
    refine ⟨?_, ?_⟩
    · intro n k u t ρ v hρ h
      cases t with
      | var i => simp only [eval] at h; exact (hρ i).get h
      | const c =>
        simp only [eval] at h
        split at h
        · next t e =>
          obtain ⟨⟨F, hF⟩, gv⟩ := ihE good_nil h
          refine ⟨⟨F + 1, ?_⟩, gv⟩
          simp only [sub, whnf, e]
          rwa [sub_nil] at hF
        · next hn =>
          cases h
          refine ⟨⟨1, ?_⟩, .other rfl⟩
          simp only [sub, whnf, Val.tm]
      | lam b => simp only [eval] at h; cases h; exact ⟨⟨1, rfl⟩, .lam hρ⟩
      | pair a b => simp only [eval] at h; cases h; exact ⟨⟨1, rfl⟩, .pair (del a hρ) (del b hρ)⟩
      | zero => simp only [eval] at h; cases h; exact ⟨⟨1, rfl⟩, .zero⟩
      | succ m => simp only [eval] at h; cases h; exact ⟨⟨1, rfl⟩, .succ (del m hρ)⟩
      | app f a =>
        simp only [eval, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨⟨F, hF⟩, gw⟩ := ihE hρ hw
        cases w with
        | lam b ρ' =>
          cases gw with | lam hρ' =>
          obtain ⟨⟨F', hF'⟩, gv⟩ := ihE (good_cons (del a hρ) hρ') h
          refine ⟨⟨max F F' + 1, ?_⟩, gv⟩
          simp only [sub, whnf, whnf_mono D (Nat.le_max_left F F') hF, Val.tm, Option.bind_some]
          rw [sub_beta]
          rw [tms_cons] at hF'
          exact whnf_mono D (Nat.le_max_right F F') hF'
        | other t =>
          cases gw with | other ht =>
          cases h
          refine ⟨⟨F + 1, ?_⟩, .other rfl⟩
          simp only [sub, whnf, hF, Option.bind_some, Val.tm]
          cases t <;> simp_all [stuck]
        | _ =>
          cases h
          exact ⟨⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩, .other rfl⟩
      | fst p =>
        simp only [eval, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨⟨F, hF⟩, gw⟩ := ihE hρ hw
        cases w with
        | pair a b =>
          cases gw with | pair ha hb =>
          obtain ⟨⟨F', hF'⟩, gv⟩ := ha.get h
          refine ⟨⟨max F F' + 1, ?_⟩, gv⟩
          simp only [sub, whnf, whnf_mono D (Nat.le_max_left F F') hF, Val.tm, Option.bind_some]
          exact whnf_mono D (Nat.le_max_right F F') hF'
        | other t =>
          cases gw with | other ht =>
          cases h
          refine ⟨⟨F + 1, ?_⟩, .other rfl⟩
          simp only [sub, whnf, hF, Option.bind_some, Val.tm]
          cases t <;> simp_all [stuck]
        | _ =>
          cases h
          exact ⟨⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩, .other rfl⟩
      | snd p =>
        simp only [eval, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨⟨F, hF⟩, gw⟩ := ihE hρ hw
        cases w with
        | pair a b =>
          cases gw with | pair ha hb =>
          obtain ⟨⟨F', hF'⟩, gv⟩ := hb.get h
          refine ⟨⟨max F F' + 1, ?_⟩, gv⟩
          simp only [sub, whnf, whnf_mono D (Nat.le_max_left F F') hF, Val.tm, Option.bind_some]
          exact whnf_mono D (Nat.le_max_right F F') hF'
        | other t =>
          cases gw with | other ht =>
          cases h
          refine ⟨⟨F + 1, ?_⟩, .other rfl⟩
          simp only [sub, whnf, hF, Option.bind_some, Val.tm]
          cases t <;> simp_all [stuck]
        | _ =>
          cases h
          exact ⟨⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩, .other rfl⟩
      | natRec z s m =>
        simp only [eval] at h
        exact ihN hρ (del m hρ) h
    · intro n k u z s ρ d v hρ hd h
      simp only [evalNat, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, h⟩ := h
      obtain ⟨⟨F, hF⟩, gw⟩ := hd.get hw
      cases w with
      | zero =>
        obtain ⟨⟨F', hF'⟩, gv⟩ := ihE hρ h
        refine ⟨⟨max F F' + 1, ?_⟩, gv⟩
        simp only [whnf, whnf_mono D (Nat.le_max_left F F') hF, Val.tm, Option.bind_some]
        exact whnf_mono D (Nat.le_max_right F F') hF'
      | succ m =>
        cases gw with | succ hm =>
        have hr := good_make (t := Tm.sub (fun i => (cons m ρ i).tm)
          (.natRec (z.ren Fin.succ) (s.ren (upr (upr Fin.succ))) (.var 0)))
          (f := fun _ => evalNat D G false z s ρ m)
          (fun v h => by rw [rec_tm]; exact ihN hρ hm h) unf
        obtain ⟨⟨F', hF'⟩, gv⟩ := ihE (good_cons hr (good_cons hm hρ)) h
        refine ⟨⟨max F F' + 1, ?_⟩, gv⟩
        simp only [whnf, whnf_mono D (Nat.le_max_left F F') hF, Val.tm, Option.bind_some]
        rw [sub_beta2]
        rw [tms_cons, make_tm, rec_tm, tms_cons] at hF'
        exact whnf_mono D (Nat.le_max_right F F') hF'
      | other t =>
          cases gw with | other ht =>
          cases h
          refine ⟨⟨F + 1, ?_⟩, .other rfl⟩
          simp only [whnf, hF, Option.bind_some, Val.tm]
          cases t <;> simp_all [stuck]
      | _ =>
        cases h
        exact ⟨⟨F + 1, by simp only [whnf, hF, Option.bind_some, Val.tm]⟩, .other rfl⟩

/-! ### Second direction: what substitution answers, the machine answers

The size of a run of `whnf` counts its steps. A delayed term is good up to size `N` if the
machine answers whenever a run of size at most `N` does. -/

inductive Run (D : Defs) : {n : Nat} → Nat → Bool → Tm n → Tm n → Prop where
  | intro {n} {u} {t : Tm n} (h : stuck t = false) : Run D 1 u t t
  | var {n} {u} {i : Fin n} : Run D 1 u (.var i) (.var i)
  | unfold {n N} {c t} {r : Tm n} (e : D c = some t) (h : Run D N true (t.sub nil) r) :
      Run D (N + 1) true (.const c) r
  | const {n} {u} {c} (e : u = true → D c = none) : Run D 1 u (.const c : Tm n) (.const c)
  | beta {n N M u} {f a : Tm n} {b r} (hf : Run D N true f (.lam b))
      (h : Run D M u (b.sub (cons a .var)) r) : Run D (N + M + 1) u (.app f a) r
  | app {n N u} {f a g : Tm n} (hf : Run D N true f g) (hg : ∀ b, g ≠ .lam b) :
      Run D (N + 1) u (.app f a) (.app g a)
  | fstPair {n N M u} {p a b r : Tm n} (hp : Run D N true p (.pair a b)) (h : Run D M u a r) :
      Run D (N + M + 1) u (.fst p) r
  | fst {n N u} {p q : Tm n} (hp : Run D N true p q) (hq : ∀ a b, q ≠ .pair a b) :
      Run D (N + 1) u (.fst p) (.fst q)
  | sndPair {n N M u} {p a b r : Tm n} (hp : Run D N true p (.pair a b)) (h : Run D M u b r) :
      Run D (N + M + 1) u (.snd p) r
  | snd {n N u} {p q : Tm n} (hp : Run D N true p q) (hq : ∀ a b, q ≠ .pair a b) :
      Run D (N + 1) u (.snd p) (.snd q)
  | recZero {n N M u} {z s} {m r : Tm n} (hm : Run D N true m .zero) (h : Run D M u z r) :
      Run D (N + M + 1) u (.natRec z s m) r
  | recSucc {n N M u} {z s} {m m' r : Tm n} (hm : Run D N true m (.succ m'))
      (h : Run D M u (s.sub (cons (.natRec z s m') (cons m' .var))) r) :
      Run D (N + M + 1) u (.natRec z s m) r
  | natRec {n N u} {z s} {m m' : Tm n} (hm : Run D N true m m') (h0 : m' ≠ .zero)
      (hs : ∀ k, m' ≠ .succ k) : Run D (N + 1) u (.natRec z s m) (.natRec z s m')

theorem Run.pos {D : Defs} {N u} {t r : Tm n} (h : Run D N u t r) : 1 ≤ N := by
  cases h <;> omega

theorem run_of_whnf (D : Defs) : ∀ {F : Nat} {n : Nat} {u} {t r : Tm n}, whnf D F u t = some r →
    ∃ N, Run D N u t r := by
  intro F
  induction F with
  | zero => intro n u t r h; simp [whnf] at h
  | succ F ih =>
    intro n u t r h
    cases t with
    | var i => cases h; exact ⟨1, .var⟩
    | const c =>
      simp only [whnf] at h
      split at h
      · next e => obtain ⟨N, h⟩ := ih h; exact ⟨_, .unfold e h⟩
      · next hn =>
        cases h
        refine ⟨1, .const fun hu => ?_⟩
        cases e : D c with
        | none => rfl
        | some t => exact absurd e (hn t hu)
    | app f a =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨N, hN⟩ := ih hg
      split at h
      · obtain ⟨M, hM⟩ := ih h; exact ⟨_, .beta hN hM⟩
      · next hne => cases h; exact ⟨_, .app hN hne⟩
    | fst p =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨N, hN⟩ := ih hg
      split at h
      · obtain ⟨M, hM⟩ := ih h; exact ⟨_, .fstPair hN hM⟩
      · next hne => cases h; exact ⟨_, .fst hN hne⟩
    | snd p =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨N, hN⟩ := ih hg
      split at h
      · obtain ⟨M, hM⟩ := ih h; exact ⟨_, .sndPair hN hM⟩
      · next hne => cases h; exact ⟨_, .snd hN hne⟩
    | natRec z s m =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨N, hN⟩ := ih hg
      split at h
      · obtain ⟨M, hM⟩ := ih h; exact ⟨_, .recZero hN hM⟩
      · obtain ⟨M, hM⟩ := ih h; exact ⟨_, .recSucc hN hM⟩
      · next h0 hs => cases h; exact ⟨_, .natRec hN h0 hs⟩
    | _ => cases h; exact ⟨1, .intro rfl⟩

theorem le_step {L M N : Nat} (h : L ≤ M) : L ≤ N + M + 1 := by omega

/-- A run with definitions unfolded, cut at the point where it meets a bare definition. -/
theorem Run.folded {D : Defs} {N} {u} {t r : Tm n} (h : Run D N u t r) : u = true →
    ∃ M r', M ≤ N ∧ Run D M false t r' ∧
      ((∃ c, r' = .const c ∧ ∃ K, K ≤ N ∧ Run D K true (.const c) r) ∨ ((∀ c, r' ≠ .const c) ∧ r' = r)) := by
  induction h with
  | intro h => exact fun _ => ⟨1, _, Nat.le_refl _, .intro h, .inr ⟨(fun c e => by subst e; cases h), rfl⟩⟩
  | var => exact fun _ => ⟨1, _, Nat.le_refl _, .var, .inr ⟨(fun _ e => by cases e), rfl⟩⟩
  | @unfold N c t r e h _ =>
    exact fun _ => ⟨1, _, Nat.succ_le_succ (Nat.zero_le _), .const (fun e => by cases e), .inl ⟨c, rfl, N + 1, Nat.le_refl _, .unfold e h⟩⟩
  | @const u c e =>
    rintro rfl
    exact ⟨1, _, Nat.le_refl _, .const (fun e => by cases e), .inl ⟨c, rfl, 1, Nat.le_refl _, .const e⟩⟩
  | @beta N M u f a b r hf h _ ih =>
    intro hu
    obtain ⟨K, r', hK, h', hr⟩ := ih hu
    refine ⟨_, r', ?_, .beta hf h', hr.imp (fun ⟨c, e, L, hL, h⟩ => ⟨c, e, L, le_step hL, h⟩) id⟩; exact Nat.succ_le_succ (Nat.add_le_add_left hK _)
  | app hf hg => exact fun _ => ⟨_, _, Nat.le_refl _, .app hf hg, .inr ⟨(fun _ e => by cases e), rfl⟩⟩
  | @fstPair N M u p a b r hp h _ ih =>
    intro hu
    obtain ⟨K, r', hK, h', hr⟩ := ih hu
    refine ⟨_, r', ?_, .fstPair hp h', hr.imp (fun ⟨c, e, L, hL, h⟩ => ⟨c, e, L, le_step hL, h⟩) id⟩; exact Nat.succ_le_succ (Nat.add_le_add_left hK _)
  | fst hf hg => exact fun _ => ⟨_, _, Nat.le_refl _, .fst hf hg, .inr ⟨(fun _ e => by cases e), rfl⟩⟩
  | @sndPair N M u p a b r hp h _ ih =>
    intro hu
    obtain ⟨K, r', hK, h', hr⟩ := ih hu
    refine ⟨_, r', ?_, .sndPair hp h', hr.imp (fun ⟨c, e, L, hL, h⟩ => ⟨c, e, L, le_step hL, h⟩) id⟩; exact Nat.succ_le_succ (Nat.add_le_add_left hK _)
  | snd hf hg => exact fun _ => ⟨_, _, Nat.le_refl _, .snd hf hg, .inr ⟨(fun _ e => by cases e), rfl⟩⟩
  | @recZero N M u z s m r hm h _ ih =>
    intro hu
    obtain ⟨K, r', hK, h', hr⟩ := ih hu
    refine ⟨_, r', ?_, .recZero hm h', hr.imp (fun ⟨c, e, L, hL, h⟩ => ⟨c, e, L, le_step hL, h⟩) id⟩; exact Nat.succ_le_succ (Nat.add_le_add_left hK _)
  | @recSucc N M u z s m m' r hm h _ ih =>
    intro hu
    obtain ⟨K, r', hK, h', hr⟩ := ih hu
    refine ⟨_, r', ?_, .recSucc hm h', hr.imp (fun ⟨c, e, L, hL, h⟩ => ⟨c, e, L, le_step hL, h⟩) id⟩; exact Nat.succ_le_succ (Nat.add_le_add_left hK _)
  | natRec hm h0 hs => exact fun _ => ⟨_, _, Nat.le_refl _, .natRec hm h0 hs, .inr ⟨(fun _ e => by cases e), rfl⟩⟩

mutual
/-- Good up to size `N`: the machine answers whenever a run of size at most `N` does. -/
inductive GoodN (D : Defs) {n : Nat} : Nat → Delayed n → Prop where
  | mk {N : Nat} {d : Delayed n}
      (h : ∀ u M r, M ≤ N → Run D M u d.tm r → ∃ v, d.get u = some v ∧ v.tm = r)
      (hv : ∀ u M r v, M ≤ N → Run D M u d.tm r → d.get u = some v → GoodVN D (N - M) v) : GoodN D N d
inductive GoodVN (D : Defs) {n : Nat} : Nat → Val n → Prop where
  | lam {N k : Nat} {b : Tm (k + 1)} {ρ : Fin k → Delayed n} (h : ∀ i, GoodN D N (ρ i)) :
      GoodVN D N (.lam b ρ)
  | pair {N : Nat} {a b : Delayed n} (ha : GoodN D N a) (hb : GoodN D N b) : GoodVN D N (.pair a b)
  | zero {N : Nat} : GoodVN D N (.zero : Val n)
  | succ {N : Nat} {m : Delayed n} (h : GoodN D N m) : GoodVN D N (.succ m)
  | other {N : Nat} {t : Tm n} (h : stuck t = true) : GoodVN D N (.other t)
end

theorem GoodN.get {D : Defs} {d : Delayed n} (h : GoodN D N d) {u M r} (hM : M ≤ N)
    (hr : Run D M u d.tm r) : ∃ v, d.get u = some v ∧ v.tm = r ∧ GoodVN D (N - M) v := by
  cases h with | mk h hv =>
  obtain ⟨v, e, ht⟩ := h u M r hM hr
  exact ⟨v, e, ht, hv u M r v hM hr e⟩

theorem GoodN.anti {D : Defs} {d : Delayed n} (h : GoodN D N d) : ∀ {N'}, N' ≤ N → GoodN D N' d := by
  refine GoodN.rec (motive_1 := fun N d _ => ∀ {N'}, N' ≤ N → GoodN D N' d)
    (motive_2 := fun N v _ => ∀ {N'}, N' ≤ N → GoodVN D N' v) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro N d h _ ih N' hN
    exact .mk (fun u M r hM hr => h u M r (by omega) hr)
      (fun u M r v hM hr e => ih u M r v (by omega) hr e (by omega))
  · intro N k b ρ _ ih N' hN; exact .lam fun i => ih i hN
  · intro N a b _ _ iha ihb N' hN; exact .pair (iha hN) (ihb hN)
  · intros; exact .zero
  · intro N m _ ih N' hN; exact .succ (ih hN)
  · intro N t h N' _; exact .other h
theorem GoodVN.anti {D : Defs} {v : Val n} (h : GoodVN D N v) {N'} (hN : N' ≤ N) : GoodVN D N' v := by
  cases h with
  | lam h => exact .lam fun i => (h i).anti hN
  | pair ha hb => exact .pair (ha.anti hN) (hb.anti hN)
  | zero => exact .zero
  | succ h => exact .succ (h.anti hN)
  | other h => exact .other h

theorem goodN_make {D : Defs} {t : Tm n} {f g}
    (hf : ∀ {M r}, M ≤ N → Run D M false t r → ∃ v, f () = some v ∧ v.tm = r ∧ GoodVN D (N - M) v)
    (hg : ∀ {c M r}, M ≤ N → Run D M true (.const c) r →
      ∃ v, g c = some v ∧ v.tm = r ∧ GoodVN D (N - M) v) : GoodN D N (Delayed.make t f g) := by
  have key : ∀ {u M r}, M ≤ N → Run D M u t r →
      ∃ v, (Delayed.make t f g).get u = some v ∧ v.tm = r ∧ GoodVN D (N - M) v := by
    intro u M r hM hr
    cases u with
    | false => exact hf hM hr
    | true =>
      obtain ⟨M', r', hM', hr', h⟩ := hr.folded rfl
      obtain ⟨v, e, ht, gv⟩ := hf (by omega) hr'
      rw [make_true, e]
      rcases h with ⟨c, rfl, K, hK, hc⟩ | ⟨hne, rfl⟩
      · obtain ⟨w, eg, hw, gw⟩ := hg (by omega) hc
        cases v <;> simp only [Val.tm, reduceCtorEq] at ht
        subst ht
        exact ⟨w, eg, hw, gw.anti (by omega)⟩
      · refine ⟨v, ?_, ht, gv.anti (by omega)⟩
        simp only [Option.bind_some]
        split
        · next c => exact absurd ht.symm (hne c)
        · rfl
  exact .mk (fun u M r hM hr => let ⟨v, e, ht, _⟩ := key hM hr; ⟨v, e, ht⟩)
    (fun u M r v hM hr e => by
      obtain ⟨w, e', _, gw⟩ := key hM hr
      cases e.symm.trans e'; exact gw)

theorem goodN_cons {D : Defs} {d : Delayed n} {ρ : Fin k → Delayed n} (hd : GoodN D N d)
    (h : ∀ i, GoodN D N (ρ i)) : ∀ i, GoodN D N (cons d ρ i) := by
  intro i; cases i using Fin.cases with | zero => exact hd | succ i => exact h i

set_option hygiene false in
/-- `omega`, away from hypotheses that make it use `Classical.choice`. -/
macro "arith" : tactic => `(tactic| ((try clear hg); (try clear h0); (try clear hs); omega))

theorem machine_complete (D : Defs) : ∀ G : Nat,
    (∀ {N n k u} {t : Tm k} {ρ : Fin k → Delayed n} {M r}, 2 * N ≤ G → (∀ i, GoodN D N (ρ i)) →
      M ≤ N → Run D M u (t.sub fun i => (ρ i).tm) r →
      ∃ v, eval D G u t ρ = some v ∧ v.tm = r ∧ GoodVN D (N - M) v) ∧
    (∀ {N n k u} {z : Tm k} {s : Tm (k + 2)} {ρ : Fin k → Delayed n} {d : Delayed n} {M r},
      2 * N ≤ G + 1 → (∀ i, GoodN D N (ρ i)) → GoodN D (N - 1) d → M ≤ N →
      Run D M u (.natRec (z.sub fun i => (ρ i).tm) (s.sub (up (up fun i => (ρ i).tm))) d.tm) r →
      ∃ v, evalNat D G u z s ρ d = some v ∧ v.tm = r ∧ GoodVN D (N - M) v) := by
  intro G
  induction G with
  | zero =>
    exact ⟨fun hN _ hM hr => False.elim (by have := hr.pos; omega), fun hN _ _ hM hr => False.elim (by have := hr.pos; omega)⟩
  | succ G ih =>
    obtain ⟨ihE, ihN⟩ := ih
    have unf : ∀ {n N c M} {r : Tm n}, 2 * N ≤ G → M ≤ N → Run D M true (.const c) r →
        ∃ v, eval D G true (.const c : Tm 0) nil = some v ∧ v.tm = r ∧ GoodVN D (N - M) v :=
      fun hN hM hr => ihE hN (fun i => i.elim0) hM hr
    have del : ∀ {n k N} (a : Tm k) {ρ : Fin k → Delayed n}, 2 * N ≤ G → (∀ i, GoodN D N (ρ i)) →
        GoodN D N (Delayed.make (a.sub fun i => (ρ i).tm) (fun _ => eval D G false a ρ)
          (fun c => eval D G true (.const c : Tm 0) nil)) :=
      fun a ρ hN hρ => goodN_make (fun hM hr => ihE hN hρ hM hr) (fun hM hr => unf hN hM hr)
    refine ⟨?_, ?_⟩
    · intro N n k u t ρ M r hN hρ hM hr
      have hp := hr.pos
      cases t with
      | var i => simp only [eval]; exact (hρ i).get hM hr
      | const c =>
        simp only [sub] at hr
        cases hr with
        | intro h => cases h
        | @unfold K _ t _ e h =>
          simp only [eval, e]
          obtain ⟨v, e, ht, gv⟩ := ihE (N := N - 1) (ρ := (nil : Fin 0 → Delayed n)) (t := t) (M := K)
            (by arith) (fun i => i.elim0) (by arith) (by rw [sub_nil]; exact h)
          exact ⟨v, e, ht, gv.anti (by arith)⟩
        | const e =>
          refine ⟨.other (.const c), ?_, rfl, .other rfl⟩
          simp only [eval]
          split
          · next e' => rw [e rfl] at e'; cases e'
          · rfl
      | lam b =>
        cases hr with | intro _ => exact ⟨_, rfl, rfl, .lam fun i => (hρ i).anti (by arith)⟩
      | pair a b =>
        cases hr with | intro _ =>
        exact ⟨_, rfl, rfl, .pair (del a (by arith) fun i => (hρ i).anti (by arith))
          (del b (by arith) fun i => (hρ i).anti (by arith))⟩
      | zero => cases hr with | intro _ => exact ⟨_, rfl, rfl, .zero⟩
      | succ m =>
        cases hr with | intro _ =>
        exact ⟨_, rfl, rfl, .succ (del m (by arith) fun i => (hρ i).anti (by arith))⟩
      | app f a =>
        simp only [sub] at hr
        simp only [eval]
        cases hr with
        | intro h => cases h
        | @beta K L _ _ _ b _ hf h =>
          have hK := hf.pos
          obtain ⟨w, e, ht, gw⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) hf
          rw [e]
          cases w <;> simp only [Val.tm, reduceCtorEq, Tm.lam.injEq] at ht
          · next b' ρ' =>
            cases gw with | lam hρ' =>
            subst ht
            rw [sub_beta] at h
            obtain ⟨v, e, ht, gv⟩ := ihE (N := N - 1 - K) (t := b') (M := L) (by arith)
              (goodN_cons (del a (by arith) fun i => (hρ i).anti (by arith)) hρ')
              (by arith) (by rw [tms_cons]; exact h)
            exact ⟨v, e, ht, gv.anti (by arith)⟩
          · subst ht; cases gw with | other h => cases h
        | app hf hg =>
          obtain ⟨w, e, ht, gw⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) hf
          rw [e]; subst ht
          cases w with
          | lam b ρ' => exact absurd rfl (hg _)
          | _ => exact ⟨_, rfl, rfl, .other rfl⟩
      | fst p =>
        simp only [sub] at hr
        simp only [eval]
        cases hr with
        | intro h => cases h
        | @fstPair K L _ _ a b _ hf h =>
          obtain ⟨w, e, ht, gw⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) hf
          rw [e]
          cases w <;> simp only [Val.tm, reduceCtorEq, Tm.pair.injEq] at ht
          · cases gw with | pair ha hb =>
            obtain ⟨rfl, rfl⟩ := ht
            obtain ⟨v, e, ht, gv⟩ := ha.get (by arith) h
            exact ⟨v, e, ht, gv.anti (by arith)⟩
          · subst ht; cases gw with | other h => cases h
        | fst hf hg =>
          obtain ⟨w, e, ht, gw⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) hf
          rw [e]; subst ht
          cases w with
          | pair a b => exact absurd rfl (hg _ _)
          | _ => exact ⟨_, rfl, rfl, .other rfl⟩
      | snd p =>
        simp only [sub] at hr
        simp only [eval]
        cases hr with
        | intro h => cases h
        | @sndPair K L _ _ a b _ hf h =>
          obtain ⟨w, e, ht, gw⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) hf
          rw [e]
          cases w <;> simp only [Val.tm, reduceCtorEq, Tm.pair.injEq] at ht
          · cases gw with | pair ha hb =>
            obtain ⟨rfl, rfl⟩ := ht
            obtain ⟨v, e, ht, gv⟩ := hb.get (by arith) h
            exact ⟨v, e, ht, gv.anti (by arith)⟩
          · subst ht; cases gw with | other h => cases h
        | snd hf hg =>
          obtain ⟨w, e, ht, gw⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) hf
          rw [e]; subst ht
          cases w with
          | pair a b => exact absurd rfl (hg _ _)
          | _ => exact ⟨_, rfl, rfl, .other rfl⟩
      | natRec z s m =>
        simp only [eval]
        exact ihN (by arith) hρ (del m (by arith) fun i => (hρ i).anti (by arith)) hM hr
    · intro N n k u z s ρ d M r hN hρ hd hM hr
      have hp := hr.pos
      simp only [evalNat]
      cases hr with
      | intro h => cases h
      | @recZero K L _ _ _ _ _ hf h =>
        have hK := hf.pos
        obtain ⟨w, e, ht, gw⟩ := hd.get (by arith) hf
        rw [e]
        cases w <;> simp only [Val.tm, reduceCtorEq] at ht
        · obtain ⟨v, e, ht, gv⟩ := ihE (N := N - 1) (by arith) (fun i => (hρ i).anti (by arith)) (by arith) h
          exact ⟨v, e, ht, gv.anti (by arith)⟩
        · subst ht; cases gw with | other h => cases h
      | @recSucc K L _ _ _ _ m' _ hf h =>
        have hK := hf.pos
        obtain ⟨w, e, ht, gw⟩ := hd.get (by arith) hf
        rw [e]
        cases w <;> simp only [Val.tm, reduceCtorEq, Tm.succ.injEq] at ht
        · next m =>
          cases gw with | succ hm =>
          subst ht
          have hρ' : ∀ i, GoodN D (N - 1 - K) (ρ i) := fun i => (hρ i).anti (by arith)
          have hr := goodN_make (N := N - 1 - K) (t := Tm.sub (fun i => (cons m ρ i).tm)
            (.natRec (z.ren Fin.succ) (s.ren (upr (upr Fin.succ))) (.var 0)))
            (f := fun _ => evalNat D G false z s ρ m)
            (g := fun c => eval D G true (.const c : Tm 0) nil)
            (fun hM h => by rw [rec_tm] at h; exact ihN (by arith) hρ' (hm.anti (by arith)) hM h)
            (fun hM hr => unf (by arith) hM hr)
          rw [sub_beta2] at h
          obtain ⟨v, e, ht, gv⟩ := ihE (N := N - 1 - K) (t := s) (M := L) (by arith)
            (goodN_cons hr (goodN_cons hm hρ')) (by arith)
            (by rw [tms_cons, make_tm, rec_tm, tms_cons]; exact h)
          exact ⟨v, e, ht, gv.anti (by arith)⟩
        · subst ht; cases gw with | other h => cases h
      | natRec hf h0 hs =>
        obtain ⟨w, e, ht, gw⟩ := hd.get (by arith) hf
        rw [e]; subst ht
        cases w with
        | zero => exact absurd rfl h0
        | succ m => exact absurd rfl (hs _)
        | _ => exact ⟨_, rfl, rfl, .other rfl⟩

/-- **The machine and substitution agree.** On a closed term, one answers `r` with some fuel
exactly when the other does. -/
theorem machine_iff (D : Defs) (u : Bool) (t r : Tm 0) :
    (∃ G v, eval D G u t (nil : Fin 0 → Delayed 0) = some v ∧ v.tm = r) ↔ ∃ F, whnf D F u t = some r := by
  have e : t.sub (fun i => ((nil : Fin 0 → Delayed 0) i).tm) = t := by
    rw [sub_nil, ← sub_nil t Tm.var, sub_var]
  constructor
  · rintro ⟨G, v, h, rfl⟩
    have := ((machine_sound D G).1 good_nil h).1
    rwa [e] at this
  · rintro ⟨F, h⟩
    obtain ⟨N, h⟩ := run_of_whnf D h
    obtain ⟨v, hv, ht, _⟩ := (machine_complete D (2 * N)).1 (N := N) (t := t)
      (ρ := (nil : Fin 0 → Delayed 0)) (Nat.le_refl _) (fun i => i.elim0) (Nat.le_refl _) (by rw [e]; exact h)
    exact ⟨_, v, hv, ht⟩

/-! ### More fuel gives the machine the same answer -/

mutual
/-- `d'` gives each answer that `d` gives, with the same term. -/
inductive Le {n : Nat} : Delayed n → Delayed n → Prop where
  | mk {d d' : Delayed n} (ht : d.tm = d'.tm) (h : ∀ u v, d.get u = some v → ∃ v', d'.get u = some v')
      (hv : ∀ u v v', d.get u = some v → d'.get u = some v' → LeV v v') : Le d d'
inductive LeV {n : Nat} : Val n → Val n → Prop where
  | lam {k : Nat} {b : Tm (k + 1)} {ρ ρ' : Fin k → Delayed n} (h : ∀ i, Le (ρ i) (ρ' i)) :
      LeV (.lam b ρ) (.lam b ρ')
  | pair {a a' b b' : Delayed n} (ha : Le a a') (hb : Le b b') : LeV (.pair a b) (.pair a' b')
  | zero : LeV .zero .zero
  | succ {m m' : Delayed n} (h : Le m m') : LeV (.succ m) (.succ m')
  | other {t : Tm n} : LeV (.other t) (.other t)
end

theorem Le.tm {d d' : Delayed n} (h : Le d d') : d.tm = d'.tm := by cases h with | mk ht _ _ => exact ht
theorem Le.get {d d' : Delayed n} (h : Le d d') {u v} (e : d.get u = some v) :
    ∃ v', d'.get u = some v' ∧ LeV v v' := by
  cases h with | mk _ h hv => obtain ⟨v', e'⟩ := h u v e; exact ⟨v', e', hv u v v' e e'⟩
theorem tms_le {ρ ρ' : Fin k → Delayed n} (h : ∀ i, Le (ρ i) (ρ' i)) :
    (fun i => (ρ i).tm) = fun i => (ρ' i).tm := funext fun i => (h i).tm
theorem LeV.tm {v v' : Val n} (h : LeV v v') : v.tm = v'.tm := by
  cases h with
  | lam h => simp only [Val.tm, tms_le h]
  | pair ha hb => simp only [Val.tm, ha.tm, hb.tm]
  | zero => rfl
  | succ h => simp only [Val.tm, h.tm]
  | other => rfl
theorem le_other {t t' : Tm n} (h : t = t') : LeV (.other t) (.other t') := h ▸ .other
theorem le_cons {d d' : Delayed n} {ρ ρ' : Fin k → Delayed n} (hd : Le d d')
    (h : ∀ i, Le (ρ i) (ρ' i)) : ∀ i, Le (cons d ρ i) (cons d' ρ' i) := by
  intro i; cases i using Fin.cases with | zero => exact hd | succ i => exact h i
theorem le_make {t t' : Tm n} {f f' g g'} (ht : t = t')
    (hf : ∀ v, f () = some v → ∃ v', f' () = some v' ∧ LeV v v')
    (hg : ∀ c v, g c = some v → ∃ v', g' c = some v' ∧ LeV v v') :
    Le (Delayed.make t f g) (Delayed.make t' f' g') := by
  have key : ∀ u v, (Delayed.make t f g).get u = some v →
      ∃ v', (Delayed.make t' f' g').get u = some v' ∧ LeV v v' := by
    intro u v h
    cases u with
    | false => exact hf v h
    | true =>
      rw [make_true, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, h⟩ := h
      obtain ⟨w', hw', l⟩ := hf w hw
      rw [make_true, hw']
      cases l with
      | @other t => cases t <;> first | exact hg _ _ h | (cases h; exact ⟨_, rfl, .other⟩)
      | lam l => cases h; exact ⟨_, rfl, .lam l⟩
      | pair a b => cases h; exact ⟨_, rfl, .pair a b⟩
      | zero => cases h; exact ⟨_, rfl, .zero⟩
      | succ l => cases h; exact ⟨_, rfl, .succ l⟩
  exact .mk ht (fun u v e => let ⟨v', e', _⟩ := key u v e; ⟨v', e'⟩) (fun u v v' e e' => by
    obtain ⟨w, ew, l⟩ := key u v e
    cases e'.symm.trans ew; exact l)

theorem machine_mono (D : Defs) : ∀ G : Nat,
    (∀ {G' n k u} {t : Tm k} {ρ ρ' : Fin k → Delayed n} {v}, G ≤ G' → (∀ i, Le (ρ i) (ρ' i)) →
      eval D G u t ρ = some v → ∃ v', eval D G' u t ρ' = some v' ∧ LeV v v') ∧
    (∀ {G' n k u} {z : Tm k} {s : Tm (k + 2)} {ρ ρ' : Fin k → Delayed n} {d d' : Delayed n} {v},
      G ≤ G' → (∀ i, Le (ρ i) (ρ' i)) → Le d d' → evalNat D G u z s ρ d = some v →
      ∃ v', evalNat D G' u z s ρ' d' = some v' ∧ LeV v v') := by
  intro G
  induction G with
  | zero => exact ⟨fun _ _ h => by simp [eval] at h, fun _ _ _ h => by simp [evalNat] at h⟩
  | succ G ih =>
    obtain ⟨ihE, ihN⟩ := ih
    refine ⟨?_, ?_⟩
    · intro G' n k u t ρ ρ' v hG hρ h
      obtain ⟨G', rfl⟩ : ∃ H, G' = H + 1 := ⟨G' - 1, by omega⟩
      have hG' : G ≤ G' := by omega
      have unf : ∀ (c : Nat) (v : Val n), eval D G true (.const c : Tm 0) nil = some v →
          ∃ v', eval D G' true (.const c : Tm 0) nil = some v' ∧ LeV v v' :=
        fun c v h => ihE hG' (fun i => i.elim0) h
      have del : ∀ a : Tm k, Le (Delayed.make (a.sub fun i => (ρ i).tm) (fun _ => eval D G false a ρ)
            (fun c => eval D G true (.const c : Tm 0) nil))
          (Delayed.make (a.sub fun i => (ρ' i).tm) (fun _ => eval D G' false a ρ')
            (fun c => eval D G' true (.const c : Tm 0) nil)) :=
        fun a => le_make (by rw [tms_le hρ]) (fun v h => ihE hG' hρ h) unf
      cases t with
      | var i => simp only [eval] at h ⊢; exact (hρ i).get h
      | const c =>
        simp only [eval] at h ⊢
        split at h
        · exact ihE hG' (fun i => i.elim0) h
        · cases h; exact ⟨_, rfl, .other⟩
      | lam b => cases h; exact ⟨_, rfl, .lam hρ⟩
      | pair a b => cases h; exact ⟨_, rfl, .pair (del a) (del b)⟩
      | zero => cases h; exact ⟨_, rfl, .zero⟩
      | succ m => cases h; exact ⟨_, rfl, .succ (del m)⟩
      | app f a =>
        simp only [eval, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨w', hw', l⟩ := ihE hG' hρ hw
        have et := l.tm
        simp only [eval, hw', Option.bind_some]
        cases l with
        | lam l => exact ihE hG' (le_cons (del a) l) h
        | _ => cases h; exact ⟨_, rfl, le_other (by rw [et, tms_le hρ])⟩
      | fst p =>
        simp only [eval, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨w', hw', l⟩ := ihE hG' hρ hw
        have et := l.tm
        simp only [eval, hw', Option.bind_some]
        cases l with
        | pair a b => exact a.get h
        | _ => cases h; exact ⟨_, rfl, le_other (congrArg Tm.fst et)⟩
      | snd p =>
        simp only [eval, Option.bind_eq_some_iff] at h
        obtain ⟨w, hw, h⟩ := h
        obtain ⟨w', hw', l⟩ := ihE hG' hρ hw
        have et := l.tm
        simp only [eval, hw', Option.bind_some]
        cases l with
        | pair a b => exact b.get h
        | _ => cases h; exact ⟨_, rfl, le_other (congrArg Tm.snd et)⟩
      | natRec z s m => simp only [eval] at h ⊢; exact ihN hG' hρ (del m) h
    · intro G' n k u z s ρ ρ' d d' v hG hρ hd h
      obtain ⟨G', rfl⟩ : ∃ H, G' = H + 1 := ⟨G' - 1, by omega⟩
      have hG' : G ≤ G' := by omega
      simp only [evalNat, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, h⟩ := h
      obtain ⟨w', hw', l⟩ := hd.get hw
      have et := l.tm
      simp only [evalNat, hw', Option.bind_some]
      cases l with
      | zero => exact ihE hG' hρ h
      | succ l =>
        refine ihE hG' (le_cons (le_make ?_ (fun v h => ihN hG' hρ l h)
          (fun c v h => ihE hG' (fun i => i.elim0) h)) (le_cons l hρ)) h
        rw [tms_le (le_cons l hρ)]
      | _ => cases h; exact ⟨_, rfl, le_other (by rw [et, tms_le hρ])⟩

#print axioms machine_iff
#print axioms machine_mono
