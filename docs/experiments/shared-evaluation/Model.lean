/-! # A small model of evaluation with sharing

For docs/design/shared-evaluation.md. The language has functions, pairs, numbers with recursion, and
definitions that can stay folded. `whnf` substitutes and evaluates an argument at each use, as Feijoa's
`whnfTm` does. `eval` runs a term in an environment. An argument is a cell of a table that `eval` passes
along, and it is evaluated when it is first needed. The table also keeps the values of definitions. After
each evaluation of a part, a collector `gc` may drop cells and move others. The facts hold for each
`gc` that is `Fair`, and `fair_of_moved` says that one is if it keeps what is still referred to.

* `machine_complete`: what `whnf` answers, `eval` answers with the same fuel.
* `machine_sound`: what `eval` answers, `whnf` answers with some fuel.
* `machine_mono`: with more fuel, `eval` gives the same answer.

Check it with `lean Model.lean`. It imports nothing. -/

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

/-! ## The evaluator with a table -/

/-- An argument: a variable of the ambient context, or the number of a cell. -/
inductive Arg (n : Nat) : Type where
  | free (i : Fin n)
  | ref (a : Nat)
/-- A value: its parts are arguments. `other` is a stuck term, already read back. -/
inductive Val (n : Nat) : Type where
  | lam {k : Nat} (b : Tm (k + 1)) (ρ : Fin k → Arg n)
  | pair (a b : Arg n)
  | zero
  | succ (m : Arg n)
  | other (t : Tm n)
/-- A term in an environment, what it reads back to, and its folded value once that is known. -/
structure Cell (n : Nat) : Type where
  {k : Nat}
  t : Tm k
  ρ : Fin k → Arg n
  tm : Tm n
  val : Option (Val n)
structure Heap (n : Nat) : Type where
  next : Nat
  cell : Nat → Option (Cell n)
  defs : Nat → Option (Val n)

def Heap.tm (H : Heap n) : Arg n → Tm n
  | .free i => .var i
  | .ref a => match H.cell a with | some c => c.tm | none => .zero
abbrev Heap.tms (H : Heap n) (ρ : Fin k → Arg n) : Fin k → Tm n := fun i => H.tm (ρ i)
def Val.tm (H : Heap n) : Val n → Tm n
  | .lam b ρ => .lam (b.sub (up (H.tms ρ)))
  | .pair a b => .pair (H.tm a) (H.tm b)
  | .zero => .zero
  | .succ m => .succ (H.tm m)
  | .other t => t

def Heap.put (H : Heap n) (a : Nat) (c : Cell n) : Nat → Option (Cell n) :=
  fun b => if b = a then some c else H.cell b
/-- A new cell for `t`. A variable needs none. -/
def Heap.alloc (H : Heap n) : {k : Nat} → Tm k → (Fin k → Arg n) → Arg n × Heap n
  | _, .var i, ρ => (ρ i, H)
  | _, t, ρ => (.ref H.next, ⟨H.next + 1, H.put H.next ⟨t, ρ, t.sub (H.tms ρ), none⟩, H.defs⟩)
def Heap.setVal (H : Heap n) (a : Nat) (c : Cell n) (v : Val n) : Heap n :=
  ⟨H.next, H.put a { c with val := some v }, H.defs⟩
def Heap.setDef (H : Heap n) (c : Nat) (v : Val n) : Heap n :=
  ⟨H.next, H.cell, fun d => if d = c then some v else H.defs d⟩

/-- An evaluator, to be called with less fuel. -/
abbrev Ev (n : Nat) := Bool → (k : Nat) → Tm k → (Fin k → Arg n) → Heap n → Option (Val n × Heap n)

/-- What drops cells after an evaluation. It gets the table from before, and the result. -/
abbrev Gc (n : Nat) := Heap n → Val n × Heap n → Val n × Heap n

/-- The value of a definition, from the table if it is there. -/
def unfold (D : Defs) (gc : Gc n) (ev : Ev n) (c : Nat) (H : Heap n) : Option (Val n × Heap n) :=
  match H.defs c with
  | some v => some (v, H)
  | none => match D c with
    | some t => ((ev true 0 t nil H).map (gc H)).map fun r => (r.1, r.2.setDef c r.1)
    | none => some (.other (.const c), H)
def finish (D : Defs) (gc : Gc n) (ev : Ev n) (u : Bool) (r : Val n × Heap n) : Option (Val n × Heap n) :=
  match u, r.1 with
  | true, .other (.const c) => unfold D gc ev c r.2
  | _, _ => some r
/-- The value of an argument, from its cell if it is there. -/
def force (D : Defs) (gc : Gc n) (ev : Ev n) (u : Bool) (x : Arg n) (H : Heap n) : Option (Val n × Heap n) :=
  match x with
  | .free i => some (.other (.var i), H)
  | .ref a => match H.cell a with
    | none => none
    | some c => match c.val with
      | some v => finish D gc ev u (v, H)
      | none => ((ev false _ c.t c.ρ H).map (gc H)).bind fun r =>
          (r.2.cell a).bind fun c' => finish D gc ev u (r.1, r.2.setVal a c' r.1)
/-- Evaluate `t`. A variable takes no fuel of its own, as with substitution. -/
def run (D : Defs) (gc : Gc n) (ev : Ev n) (u : Bool) : {k : Nat} → Tm k → (Fin k → Arg n) → Heap n →
    Option (Val n × Heap n)
  | _, .var i, ρ, H => force D gc ev u (ρ i) H
  | _, t, ρ, H => ev u _ t ρ H

/-- The recursor of a delayed recursive result: its number is the first variable. -/
def recTm (z : Tm k) (s : Tm (k + 2)) : Tm (k + 1) :=
  .natRec (z.ren Fin.succ) (s.ren (upr (upr Fin.succ))) (.var 0)

def eval (D : Defs) (gc : Gc n) : Nat → Ev n
  | 0, _, _, _, _, _ => none
  | G + 1, u, _, t, ρ, H => match t with
    | .var i => force D gc (eval D gc G) u (ρ i) H
    | .const c => if u then unfold D gc (eval D gc G) c H else some (.other (.const c), H)
    | .lam b => some (.lam b ρ, H)
    | .pair a b =>
      let x := H.alloc a ρ
      let y := x.2.alloc b ρ
      some (.pair x.1 y.1, y.2)
    | .zero => some (.zero, H)
    | .succ m => let x := H.alloc m ρ; some (.succ x.1, x.2)
    | .app f a => ((run D gc (eval D gc G) true f ρ H).map (gc H)).bind fun r => match r.1 with
      | .lam b ρ' => let x := r.2.alloc a ρ; run D gc (eval D gc G) u b (cons x.1 ρ') x.2
      | v => some (.other (.app (v.tm r.2) (a.sub (r.2.tms ρ))), r.2)
    | .fst p => ((run D gc (eval D gc G) true p ρ H).map (gc H)).bind fun r => match r.1 with
      | .pair a _ => force D gc (eval D gc G) u a r.2
      | v => some (.other (.fst (v.tm r.2)), r.2)
    | .snd p => ((run D gc (eval D gc G) true p ρ H).map (gc H)).bind fun r => match r.1 with
      | .pair _ b => force D gc (eval D gc G) u b r.2
      | v => some (.other (.snd (v.tm r.2)), r.2)
    | .natRec z s m => ((run D gc (eval D gc G) true m ρ H).map (gc H)).bind fun r => match r.1 with
      | .zero => run D gc (eval D gc G) u z ρ r.2
      | .succ m =>
        let x := r.2.alloc (recTm z s) (cons m ρ)
        run D gc (eval D gc G) u s (cons x.1 (cons m ρ)) x.2
      | v => some (.other (.natRec (z.sub (r.2.tms ρ)) (s.sub (up (up (r.2.tms ρ)))) (v.tm r.2)), r.2)

/-- Evaluate a term with an empty table and read the value back. -/
def machine (D : Defs) (gc : Gc n) (G : Nat) (u : Bool) (t : Tm n) : Option (Tm n) :=
  (run D gc (eval D gc G) u t Arg.free ⟨0, fun _ => none, fun _ => none⟩).map fun r => r.1.tm r.2

/-! ## Facts about substitution alone -/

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

theorem whnf_det {D : Defs} {F G u} {t r s : Tm n} (h : whnf D F u t = some r)
    (h' : whnf D G u t = some s) : r = s := by
  have a := whnf_mono D (Nat.le_max_left F G) h
  have b := whnf_mono D (Nat.le_max_right F G) h'
  exact Option.some.inj (a.symm.trans b)

/-- With the same fuel, the folded evaluation answers too, with the same or with a definition that
    unfolds to it. -/
theorem whnf_folded (D : Defs) : ∀ {F : Nat} {n : Nat} {t r : Tm n}, whnf D F true t = some r →
    ∃ r', whnf D F false t = some r' ∧
      ((∃ c, r' = .const c ∧ whnf D F true (.const c : Tm n) = some r) ∨ ((∀ c, r' ≠ .const c) ∧ r' = r)) := by
  intro F
  induction F with
  | zero => intro n t r h; simp [whnf] at h
  | succ F ih =>
    intro n t r h
    have go : ∀ {t' : Tm n}, whnf D F true t' = some r → ∃ r', whnf D F false t' = some r' ∧
        ((∃ c, r' = .const c ∧ whnf D (F + 1) true (.const c : Tm n) = some r) ∨
          ((∀ c, r' ≠ .const c) ∧ r' = r)) := by
      intro t' h'
      obtain ⟨r', h1, h2⟩ := ih h'
      exact ⟨r', h1, h2.imp (fun ⟨c, e, h⟩ => ⟨c, e, whnf_mono D (Nat.le_succ F) h⟩) id⟩
    cases t with
    | const c => exact ⟨.const c, by simp [whnf], .inl ⟨c, rfl, h⟩⟩
    | app f a =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      simp only [whnf, hg, Option.bind_some]
      split at h
      · exact go h
      · cases h; exact ⟨_, rfl, .inr ⟨by simp, rfl⟩⟩
    | fst p =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      simp only [whnf, hg, Option.bind_some]
      split at h
      · exact go h
      · cases h; exact ⟨_, rfl, .inr ⟨by simp, rfl⟩⟩
    | snd p =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      simp only [whnf, hg, Option.bind_some]
      split at h
      · exact go h
      · cases h; exact ⟨_, rfl, .inr ⟨by simp, rfl⟩⟩
    | natRec z s m =>
      simp only [whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      simp only [whnf, hg, Option.bind_some]
      split at h
      · exact go h
      · exact go h
      · cases h; exact ⟨_, rfl, .inr ⟨by simp, rfl⟩⟩
    | _ => simp only [whnf, Option.some.injEq] at h; subst h; exact ⟨_, rfl, .inr ⟨by simp, rfl⟩⟩

/-! ## The table is right -/

def Arg.In (H : Heap n) : Arg n → Prop
  | .free _ => True
  | .ref a => ∃ c, H.cell a = some c
def Val.In (H : Heap n) : Val n → Prop
  | .lam _ ρ => ∀ i, (ρ i).In H
  | .pair a b => a.In H ∧ b.In H
  | .zero => True
  | .succ m => m.In H
  | .other t => stuck t = true
def isVar : Tm n → Bool
  | .var _ => true
  | _ => false
structure Cell.Ok (D : Defs) (H : Heap n) (c : Cell n) : Prop where
  var : isVar c.t = false
  env : ∀ i, (c.ρ i).In H
  tm : c.tm = c.t.sub (H.tms c.ρ)
  val : ∀ v, c.val = some v → v.In H ∧ ∃ F, whnf D F false c.tm = some (v.tm H)
structure Heap.Ok (D : Defs) (H : Heap n) : Prop where
  fresh : ∀ a, H.next ≤ a → H.cell a = none
  cell : ∀ a c, H.cell a = some c → c.Ok D H
  defs : ∀ c v, H.defs c = some v → v.In H ∧ ∃ F, whnf D F true (.const c) = some (v.tm H)
/-- `H'` has the cells of `H`, and they stand for the same terms. -/
def Heap.Le (H H' : Heap n) : Prop :=
  ∀ a c, H.cell a = some c → ∃ c', H'.cell a = some c' ∧ c'.tm = c.tm

theorem Heap.Le.refl (H : Heap n) : H.Le H := fun _ c h => ⟨c, h, rfl⟩
theorem Heap.Le.trans {H H' H'' : Heap n} (h : H.Le H') (h' : H'.Le H'') : H.Le H'' := by
  intro a c e
  obtain ⟨c', e', t'⟩ := h a c e
  obtain ⟨c'', e'', t''⟩ := h' a c' e'
  exact ⟨c'', e'', t''.trans t'⟩
theorem Arg.In.mono {H H' : Heap n} (h : H.Le H') {x : Arg n} (hx : x.In H) : x.In H' := by
  cases x with
  | free i => trivial
  | ref a => obtain ⟨c, e⟩ := hx; obtain ⟨c', e', _⟩ := h a c e; exact ⟨c', e'⟩
theorem Heap.Le.tm {H H' : Heap n} (h : H.Le H') {x : Arg n} (hx : x.In H) : H'.tm x = H.tm x := by
  cases x with
  | free i => rfl
  | ref a => obtain ⟨c, e⟩ := hx; obtain ⟨c', e', t⟩ := h a c e; simp only [Heap.tm, e, e', t]
theorem Heap.Le.tms {H H' : Heap n} (h : H.Le H') {ρ : Fin k → Arg n} (hρ : ∀ i, (ρ i).In H) :
    H'.tms ρ = H.tms ρ := funext fun i => h.tm (hρ i)
theorem Val.In.mono {H H' : Heap n} (h : H.Le H') {v : Val n} (hv : v.In H) : v.In H' := by
  cases v with
  | lam b ρ => exact fun i => (hv i).mono h
  | pair a b => exact ⟨hv.1.mono h, hv.2.mono h⟩
  | zero => trivial
  | succ m => exact Arg.In.mono h hv
  | other t => exact hv
theorem Heap.Le.val {H H' : Heap n} (h : H.Le H') {v : Val n} (hv : v.In H) : v.tm H' = v.tm H := by
  cases v with
  | lam b ρ => simp only [Val.tm, h.tms hv]
  | pair a b => simp only [Val.tm, h.tm hv.1, h.tm hv.2]
  | zero => rfl
  | succ m => simp only [Val.tm, h.tm hv]
  | other t => rfl
theorem Cell.Ok.mono {D : Defs} {H H' : Heap n} (h : H.Le H') {c : Cell n} (hc : c.Ok D H) :
    c.Ok D H' where
  var := hc.var
  env i := (hc.env i).mono h
  tm := by rw [hc.tm, h.tms hc.env]
  val v e := by
    obtain ⟨hv, F, hF⟩ := hc.val v e
    exact ⟨hv.mono h, F, by rw [hF, h.val hv]⟩

theorem in_cons {H : Heap n} {x : Arg n} {ρ : Fin k → Arg n} (hx : x.In H) (hρ : ∀ i, (ρ i).In H) :
    ∀ i, (cons x ρ i).In H := by
  intro i; cases i using Fin.cases with | zero => exact hx | succ i => exact hρ i
theorem tms_cons (H : Heap n) (x : Arg n) (ρ : Fin k → Arg n) :
    H.tms (cons x ρ) = cons (H.tm x) (H.tms ρ) := by
  funext i; cases i using Fin.cases <;> rfl

/-- What a step that starts with the table `H` has to give. -/
structure Step (D : Defs) (H : Heap n) (u : Bool) (t : Tm n) (r : Val n × Heap n) : Prop where
  ok : r.2.Ok D
  le : H.Le r.2
  val : r.1.In r.2
  ans : ∃ F, whnf D F u t = some (r.1.tm r.2)

theorem alloc_ok {D : Defs} {H : Heap n} (hH : H.Ok D) {t : Tm k} {ρ : Fin k → Arg n}
    (hρ : ∀ i, (ρ i).In H) : (H.alloc t ρ).2.Ok D ∧ H.Le (H.alloc t ρ).2 ∧
      (H.alloc t ρ).1.In (H.alloc t ρ).2 ∧ (H.alloc t ρ).2.tm (H.alloc t ρ).1 = t.sub (H.tms ρ) := by
  have new : isVar t = false → let H' : Heap n :=
        ⟨H.next + 1, H.put H.next ⟨t, ρ, t.sub (H.tms ρ), none⟩, H.defs⟩
      H'.Ok D ∧ H.Le H' ∧ (Arg.ref H.next).In H' ∧ H'.tm (.ref H.next) = t.sub (H.tms ρ) := by
    intro ht H'
    have hn : H.cell H.next = none := hH.fresh _ (Nat.le_refl _)
    have le : H.Le H' := by
      intro a c e
      refine ⟨c, ?_, rfl⟩
      show H.put H.next _ a = some c
      unfold Heap.put
      split
      · next h => subst h; rw [hn] at e; cases e
      · exact e
    refine ⟨⟨?_, ?_, ?_⟩, le, ⟨_, ite_eq_left rfl⟩, ?_⟩
    · intro a ha
      have ha : H.next + 1 ≤ a := ha
      show H.put H.next _ a = none
      unfold Heap.put
      rw [ite_eq_right (by omega)]
      exact hH.fresh a (by omega)
    · intro a c e
      have e : H.put H.next _ a = some c := e
      unfold Heap.put at e
      split at e
      · cases e
        exact ⟨ht, fun i => (hρ i).mono le, by rw [le.tms hρ], fun v h => by cases h⟩
      · exact (hH.cell a c e).mono le
    · intro c v e
      obtain ⟨hv, F, hF⟩ := hH.defs c v e
      exact ⟨hv.mono le, F, by rw [hF, le.val hv]⟩
    · show (match H.put H.next _ H.next with | some c => c.tm | none => .zero) = _
      simp only [Heap.put, ite_true]
  cases t with
  | var i => exact ⟨hH, .refl H, hρ i, rfl⟩
  | _ => exact new rfl

theorem setVal_ok {D : Defs} {H : Heap n} (hH : H.Ok D) {a : Nat} {c : Cell n} {v : Val n}
    (e : H.cell a = some c) (hv : v.In H) (hw : ∃ F, whnf D F false c.tm = some (v.tm H)) :
    (H.setVal a c v).Ok D ∧ H.Le (H.setVal a c v) := by
  have le : H.Le (H.setVal a c v) := by
    intro b d h
    by_cases hb : b = a
    · subst hb; rw [e] at h; cases h; exact ⟨_, ite_eq_left rfl, rfl⟩
    · exact ⟨d, (ite_eq_right hb).trans h, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, le⟩
  · intro b hb
    have hb' := hH.fresh b hb
    refine (ite_eq_right fun h => ?_).trans hb'
    subst h; rw [e] at hb'; cases hb'
  · intro b d h
    have h : H.put a _ b = some d := h
    unfold Heap.put at h
    split at h
    · cases h
      have hc := (hH.cell a c e).mono le
      refine ⟨hc.var, hc.env, hc.tm, fun w h => ?_⟩
      cases h
      obtain ⟨F, hF⟩ := hw
      exact ⟨hv.mono le, F, by rw [← le.val hv] at hF; exact hF⟩
    · exact (hH.cell b d h).mono le
  · intro d w h
    obtain ⟨hw, F, hF⟩ := hH.defs d w h
    exact ⟨hw.mono le, F, by rw [hF, le.val hw]⟩

theorem setDef_ok {D : Defs} {H : Heap n} (hH : H.Ok D) {c : Nat} {v : Val n} (hv : v.In H)
    (hw : ∃ F, whnf D F true (.const c) = some (v.tm H)) :
    (H.setDef c v).Ok D ∧ H.Le (H.setDef c v) := by
  have le : H.Le (H.setDef c v) := fun a c h => ⟨c, h, rfl⟩
  refine ⟨⟨hH.fresh, fun a d h => (hH.cell a d h).mono le, ?_⟩, le⟩
  intro d w h
  have h : (if d = c then some v else H.defs d) = some w := h
  split at h
  · next e =>
    cases h; subst e
    obtain ⟨F, hF⟩ := hw
    exact ⟨hv.mono le, F, by rw [hF, le.val hv]⟩
  · obtain ⟨hw, F, hF⟩ := hH.defs d w h
    exact ⟨hw.mono le, F, by rw [hF, le.val hw]⟩

/-! ## Dropping and moving cells -/

/-- A collector may change the table and the value, if the result is still right. -/
def Fair (D : Defs) (gc : Gc n) : Prop :=
  ∀ {H : Heap n} {u t r}, Step D H u t r → Step D H u t (gc H r)

theorem fair_id (D : Defs) : Fair (n := n) D fun _ r => r := fun h => h

theorem Fair.part {D : Defs} {gc : Gc n} (hgc : Fair D gc) {H : Heap n} {u t} {o : Option (Val n × Heap n)}
    (h : ∀ r, o = some r → Step D H u t r) {s} (hs : o.map (gc H) = some s) : Step D H u t s := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact hgc (h r hr)

def Arg.move (φ : Nat → Nat) : Arg n → Arg n
  | .free i => .free i
  | .ref a => .ref (φ a)
def Val.move (φ : Nat → Nat) : Val n → Val n
  | .lam b ρ => .lam b fun i => (ρ i).move φ
  | .pair a b => .pair (a.move φ) (b.move φ)
  | .zero => .zero
  | .succ m => .succ (m.move φ)
  | .other t => .other t
def Cell.move (φ : Nat → Nat) (c : Cell n) : Cell n :=
  { c with ρ := fun i => (c.ρ i).move φ, val := c.val.map (Val.move φ) }
def Arg.Live (L : Nat → Prop) : Arg n → Prop
  | .free _ => True
  | .ref a => L a
def Val.Live (L : Nat → Prop) : Val n → Prop
  | .lam _ ρ => ∀ i, (ρ i).Live L
  | .pair a b => a.Live L ∧ b.Live L
  | .zero => True
  | .succ m => m.Live L
  | .other _ => True

/-- `r'` has the live cells of `r`, at the places that `φ` gives. The cells of `H` are live and stay
    where they are, and what the value, a live cell or a definition refers to is live. -/
structure Moved (H : Heap n) (r r' : Val n × Heap n) (L : Nat → Prop) (φ : Nat → Nat) : Prop where
  old : ∀ a c, H.cell a = some c → L a ∧ φ a = a
  value : r.1.Live L ∧ r'.1 = r.1.move φ
  live : ∀ a c, L a → r.2.cell a = some c → (∀ i, (c.ρ i).Live L) ∧ (∀ v, c.val = some v → v.Live L) ∧
    r'.2.cell (φ a) = some (c.move φ)
  only : ∀ b c', r'.2.cell b = some c' → ∃ a c, L a ∧ r.2.cell a = some c ∧ c' = c.move φ
  fresh : ∀ a, r'.2.next ≤ a → r'.2.cell a = none
  defs : ∀ c, (∀ v, r.2.defs c = some v → v.Live L) ∧ r'.2.defs c = (r.2.defs c).map (Val.move φ)

theorem fair_of_moved {D : Defs} {gc : Gc n}
    (h : ∀ H r, gc H r = r ∨ ∃ L φ, Moved H r (gc H r) L φ) : Fair D gc := by
  intro H u t r st
  rcases h H r with e | ⟨L, φ, m⟩
  · rw [e]; exact st
  generalize gc H r = r' at m
  have arg : ∀ {x : Arg n}, x.In r.2 → x.Live L → (x.move φ).In r'.2 ∧ r'.2.tm (x.move φ) = r.2.tm x := by
    intro x hx hl
    cases x with
    | free i => exact ⟨trivial, rfl⟩
    | ref a =>
      obtain ⟨c, e⟩ := hx
      have e' := (m.live a c hl e).2.2
      exact ⟨⟨_, e'⟩, by simp only [Heap.tm, Arg.move, e, e', Cell.move]⟩
  have env : ∀ {k} {ρ : Fin k → Arg n}, (∀ i, (ρ i).In r.2) → (∀ i, (ρ i).Live L) →
      r'.2.tms (fun i => (ρ i).move φ) = r.2.tms ρ := fun h h' => funext fun i => (arg (h i) (h' i)).2
  have val : ∀ {v : Val n}, v.In r.2 → v.Live L → (v.move φ).In r'.2 ∧ (v.move φ).tm r'.2 = v.tm r.2 := by
    intro v hv hl
    cases v with
    | lam b ρ => exact ⟨fun i => (arg (hv i) (hl i)).1, by simp only [Val.move, Val.tm, env hv hl]⟩
    | pair a b =>
      have ha := arg hv.1 hl.1
      have hb := arg hv.2 hl.2
      exact ⟨⟨ha.1, hb.1⟩, by simp only [Val.move, Val.tm, ha.2, hb.2]⟩
    | zero => exact ⟨trivial, rfl⟩
    | succ m => have hm := arg hv hl; exact ⟨hm.1, by simp only [Val.move, Val.tm, hm.2]⟩
    | other t => exact ⟨hv, rfl⟩
  have hv := val st.val m.value.1
  rw [← m.value.2] at hv
  refine ⟨⟨m.fresh, ?_, ?_⟩, ?_, hv.1, ?_⟩
  · intro b c' e'
    obtain ⟨a, c, hL, e, rfl⟩ := m.only b c' e'
    obtain ⟨hρ, hval, _⟩ := m.live a c hL e
    have hc := st.ok.cell a c e
    refine ⟨hc.var, fun i => (arg (hc.env i) (hρ i)).1, ?_, ?_⟩
    · show c.tm = c.t.sub (r'.2.tms fun i => (c.ρ i).move φ)
      rw [env hc.env hρ, ← hc.tm]
    · intro w hw
      obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨hv, F, hF⟩ := hc.val v ev
      have := val hv (hval v ev)
      exact ⟨this.1, F, by rw [this.2]; exact hF⟩
  · intro c w hw
    rw [(m.defs c).2] at hw
    obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨hv, F, hF⟩ := st.ok.defs c v ev
    have := val hv ((m.defs c).1 v ev)
    exact ⟨this.1, F, by rw [this.2]; exact hF⟩
  · intro a c e
    obtain ⟨hL, ea⟩ := m.old a c e
    obtain ⟨c1, e1, t1⟩ := st.le a c e
    have e2 := (m.live a c1 hL e1).2.2
    rw [ea] at e2
    exact ⟨_, e2, t1⟩
  · obtain ⟨F, hF⟩ := st.ans
    exact ⟨F, by rw [hv.2]; exact hF⟩

/-! ## First direction: what the machine answers, substitution answers -/

def Good (D : Defs) (ev : Ev n) : Prop := ∀ {u k} {t : Tm k} {ρ : Fin k → Arg n} {H : Heap n} {r},
  H.Ok D → (∀ i, (ρ i).In H) → ev u k t ρ H = some r → Step D H u (t.sub (H.tms ρ)) r

theorem good_unfold {D : Defs} {gc : Gc n} {ev : Ev n} (hgc : Fair D gc) (hev : Good D ev) {c} {H : Heap n} {r} (hH : H.Ok D)
    (h : unfold D gc ev c H = some r) : Step D H true (.const c) r := by
  unfold unfold at h
  split at h
  · next v e => cases h; exact ⟨hH, .refl H, (hH.defs c v e).1, (hH.defs c v e).2⟩
  · split at h
    · next t e =>
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      have st := hgc.part (fun _ h => hev hH (fun i => i.elim0) h) hs
      obtain ⟨F, hF⟩ := st.ans
      rw [sub_nil] at hF
      have hw : ∃ F, whnf D F true (.const c) = some (s.1.tm s.2) :=
        ⟨F + 1, by simp only [whnf, e]; exact hF⟩
      obtain ⟨ok, le⟩ := setDef_ok st.ok st.val hw
      obtain ⟨G, hG⟩ := hw
      exact ⟨ok, st.le.trans le, st.val.mono le, G, by rw [hG, ← le.val st.val]⟩
    · next e => cases h; exact ⟨hH, .refl H, rfl, 1, by simp [whnf, e, Val.tm]⟩

theorem good_finish {D : Defs} {gc : Gc n} {ev : Ev n} (hgc : Fair D gc) (hev : Good D ev) {H : Heap n} {t : Tm n} {s r}
    (hs : Step D H false t s) {u} (h : finish D gc ev u s = some r) : Step D H u t r := by
  obtain ⟨F, hF⟩ := hs.ans
  cases u with
  | false => cases h; exact hs
  | true =>
    unfold finish at h
    split at h
    · next c _ e =>
      have st := good_unfold hgc hev hs.ok h
      obtain ⟨G, hG⟩ := st.ans
      rw [e] at hF
      exact ⟨st.ok, hs.le.trans st.le, st.val, (whnf_unfold D hF).1 hG ⟨c, rfl⟩⟩
    · next hne =>
      cases h
      refine ⟨hs.ok, hs.le, hs.val, (whnf_unfold D hF).2 fun c hc => ?_⟩
      cases e : s.1 with
      | other t => rw [e] at hc; exact hne c rfl (by rw [e]; exact congrArg _ hc)
      | _ => rw [e] at hc; simp [Val.tm] at hc

theorem good_force {D : Defs} {gc : Gc n} {ev : Ev n} (hgc : Fair D gc) (hev : Good D ev) {u} {x : Arg n} {H : Heap n} {r}
    (hH : H.Ok D) (hx : x.In H) (h : force D gc ev u x H = some r) : Step D H u (H.tm x) r := by
  unfold force at h
  split at h
  · cases h; exact ⟨hH, .refl H, rfl, 1, rfl⟩
  · next a =>
    split at h
    · cases h
    · next c e =>
      have hc := hH.cell a c e
      have et : H.tm (.ref a) = c.tm := by simp only [Heap.tm, e]
      rw [et]
      split at h
      · next v ev' =>
        obtain ⟨hv, hw⟩ := hc.val v ev'
        exact good_finish hgc hev ⟨hH, .refl H, hv, hw⟩ h
      · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c', e', h⟩ := Option.bind_eq_some_iff.1 h
        have st := hgc.part (fun _ h => hev hH hc.env h) hs
        rw [← hc.tm] at st
        obtain ⟨d, ed, td⟩ := st.le a c e
        rw [e'] at ed; cases ed
        have hw : ∃ F, whnf D F false c'.tm = some (s.1.tm s.2) := by rw [td]; exact st.ans
        obtain ⟨ok, le⟩ := setVal_ok st.ok e' st.val hw
        refine good_finish hgc hev ⟨ok, st.le.trans le, st.val.mono le, ?_⟩ h
        obtain ⟨F, hF⟩ := st.ans
        exact ⟨F, by rw [hF, ← le.val st.val]⟩

theorem good_run {D : Defs} {gc : Gc n} {ev : Ev n} (hgc : Fair D gc) (hev : Good D ev) {u k} {t : Tm k} {ρ : Fin k → Arg n}
    {H : Heap n} {r} (hH : H.Ok D) (hρ : ∀ i, (ρ i).In H) (h : run D gc ev u t ρ H = some r) :
    Step D H u (t.sub (H.tms ρ)) r := by
  cases t with
  | var i => exact good_force hgc hev hH (hρ i) h
  | _ => exact hev hH hρ h

/-- The term of the delayed recursive result. -/
theorem rec_tm (z : Tm k) (s : Tm (k + 2)) (m : Tm n) (σ : Fin k → Tm n) :
    (recTm z s).sub (cons m σ) = .natRec (z.sub σ) (s.sub (up (up σ))) m := by
  simp only [recTm, sub, sub_ren, cons_zero, cons_succ]
  congr 2; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Step.then {D : Defs} {H : Heap n} {u v} {t t' t'' : Tm n} {s r : Val n × Heap n}
    (hs : Step D H u t s) (hr : Step D s.2 v t' r)
    (hw : ∀ {F G}, whnf D F u t = some (s.1.tm s.2) → whnf D G v t' = some (r.1.tm r.2) →
      whnf D (max F G + 1) v t'' = some (r.1.tm r.2)) : Step D H v t'' r := by
  obtain ⟨F, hF⟩ := hs.ans
  obtain ⟨G, hG⟩ := hr.ans
  exact ⟨hr.ok, hs.le.trans hr.le, hr.val, _, hw hF hG⟩

theorem eval_good {D : Defs} {gc : Gc n} (hgc : Fair D gc) : ∀ G : Nat, Good D (eval D gc G) := by
  intro G
  induction G with
  | zero => intro u k t ρ H r _ _ h; simp [eval] at h
  | succ G ih =>
    intro u k t ρ H r hH hρ h
    have L : ∀ {F G u} {t r : Tm n}, whnf D F u t = some r → whnf D (max F G) u t = some r :=
      fun h => whnf_mono D (Nat.le_max_left _ _) h
    have R : ∀ {F G u} {t r : Tm n}, whnf D G u t = some r → whnf D (max F G) u t = some r :=
      fun h => whnf_mono D (Nat.le_max_right _ _) h
    cases t with
    | var i => exact good_force hgc ih hH (hρ i) h
    | const c =>
      simp only [eval] at h
      split at h
      · next hu => subst hu; exact good_unfold hgc ih hH h
      · next hu =>
        cases h
        exact ⟨hH, .refl H, rfl, 1, by cases u <;> simp_all [sub, whnf, Val.tm]⟩
    | lam b => cases h; exact ⟨hH, .refl H, hρ, 1, rfl⟩
    | pair a b =>
      cases h
      obtain ⟨ok, le, hx, ex⟩ := alloc_ok hH (t := a) hρ
      obtain ⟨ok', le', hy, ey⟩ := alloc_ok ok (t := b) fun i => (hρ i).mono le
      refine ⟨ok', le.trans le', ⟨hx.mono le', hy⟩, 1, ?_⟩
      simp only [sub, whnf, Val.tm, le'.tm hx, ex, ey, le.tms hρ]
    | zero => cases h; exact ⟨hH, .refl H, trivial, 1, rfl⟩
    | succ m =>
      cases h
      obtain ⟨ok, le, hx, ex⟩ := alloc_ok hH (t := m) hρ
      exact ⟨ok, le, hx, 1, by simp only [sub, whnf, Val.tm, ex]⟩
    | app f a =>
      obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
      have st := hgc.part (fun _ h => good_run hgc ih hH hρ h) hs
      have hρ1 := fun i => (hρ i).mono st.le
      have e1 : H1.tms ρ = H.tms ρ := st.le.tms hρ
      cases w with
      | lam b ρ' =>
        obtain ⟨ok, le, hx, ex⟩ := alloc_ok st.ok (t := a) hρ1
        have st' := good_run hgc ih ok (in_cons hx fun i => (st.val i).mono le) h
        refine st.then ⟨st'.ok, le.trans st'.le, st'.val, st'.ans⟩ fun hF hG => ?_
        rw [tms_cons, ex, le.tms st.val, e1] at hG
        simp only [sub, whnf, L hF, Val.tm, Option.bind_some, sub_beta]
        exact R hG
      | other t =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        refine ⟨st.ok, st.le, rfl, F + 1, ?_⟩
        have ht : stuck t = true := st.val
        simp only [sub, whnf, hF, Option.bind_some, Val.tm, e1]
        cases t <;> simp_all [stuck]
      | _ =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        exact ⟨st.ok, st.le, rfl, F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm, e1]⟩
    | fst p =>
      obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
      have st := hgc.part (fun _ h => good_run hgc ih hH hρ h) hs
      cases w with
      | pair a b =>
        refine st.then (good_force hgc ih st.ok st.val.1 h) fun hF hG => ?_
        simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
        exact R hG
      | other t =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        refine ⟨st.ok, st.le, rfl, F + 1, ?_⟩
        have ht : stuck t = true := st.val
        simp only [sub, whnf, hF, Option.bind_some, Val.tm]
        cases t <;> simp_all [stuck]
      | _ =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        exact ⟨st.ok, st.le, rfl, F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩
    | snd p =>
      obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
      have st := hgc.part (fun _ h => good_run hgc ih hH hρ h) hs
      cases w with
      | pair a b =>
        refine st.then (good_force hgc ih st.ok st.val.2 h) fun hF hG => ?_
        simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
        exact R hG
      | other t =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        refine ⟨st.ok, st.le, rfl, F + 1, ?_⟩
        have ht : stuck t = true := st.val
        simp only [sub, whnf, hF, Option.bind_some, Val.tm]
        cases t <;> simp_all [stuck]
      | _ =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        exact ⟨st.ok, st.le, rfl, F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩
    | natRec z s m =>
      obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
      have st := hgc.part (fun _ h => good_run hgc ih hH hρ h) hs
      have hρ1 := fun i => (hρ i).mono st.le
      have e1 : H1.tms ρ = H.tms ρ := st.le.tms hρ
      cases w with
      | zero =>
        refine st.then (good_run hgc ih st.ok hρ1 h) fun hF hG => ?_
        rw [e1] at hG
        simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
        exact R hG
      | succ m' =>
        have hm : m'.In H1 := st.val
        have hc := in_cons hm hρ1
        obtain ⟨ok, le, hx, ex⟩ := alloc_ok st.ok (t := recTm z s) hc
        have st' := good_run hgc ih ok (in_cons hx fun i => (hc i).mono le) h
        refine st.then ⟨st'.ok, le.trans st'.le, st'.val, st'.ans⟩ fun hF hG => ?_
        rw [tms_cons, ex, le.tms hc, tms_cons, rec_tm, e1] at hG
        simp only [sub, whnf, L hF, Val.tm, Option.bind_some, sub_beta2]
        exact R hG
      | other t =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        refine ⟨st.ok, st.le, rfl, F + 1, ?_⟩
        have ht : stuck t = true := st.val
        simp only [sub, whnf, hF, Option.bind_some, Val.tm, e1]
        cases t <;> simp_all [stuck]
      | _ =>
        cases h
        obtain ⟨F, hF⟩ := st.ans
        exact ⟨st.ok, st.le, rfl, F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm, e1]⟩

/-! ## Second direction: what substitution answers, the machine answers with the same fuel -/

def Enough (D : Defs) (F : Nat) (ev : Ev n) : Prop :=
  ∀ {u k} {t : Tm k} {ρ : Fin k → Arg n} {H : Heap n} {r}, H.Ok D → (∀ i, (ρ i).In H) →
    isVar t = false → whnf D F u (t.sub (H.tms ρ)) = some r → ∃ s, ev u k t ρ H = some s

theorem enough_unfold {D : Defs} {gc : Gc n} {ev : Ev n} {F} (hev : Enough D F ev) {c} {H : Heap n} {r}
    (hH : H.Ok D) (h : whnf D (F + 1) true (.const c : Tm n) = some r) :
    ∃ s, unfold D gc ev c H = some s := by
  unfold unfold
  split
  · exact ⟨_, rfl⟩
  · split
    · next t e =>
      simp only [whnf, e] at h
      rw [← sub_nil t (H.tms nil)] at h
      obtain ⟨s, hs⟩ := hev hH (fun i => i.elim0) (by cases t <;> first | rfl | next i => exact i.elim0) h
      exact ⟨_, by rw [hs]; rfl⟩
    · exact ⟨_, rfl⟩

/-- `s` is a folded value of `t`, found by the machine. -/
theorem enough_finish {D : Defs} {gc : Gc n} {ev : Ev n} {F} (hev : Enough D F ev) {H : Heap n} {t : Tm n} {s u r}
    (hs : Step D H false t s) (h : whnf D F u t = some r) : ∃ s', finish D gc ev u s = some s' := by
  cases u with
  | false => exact ⟨s, rfl⟩
  | true =>
    unfold finish
    split
    · next c _ e =>
      obtain ⟨r', h', hr⟩ := whnf_folded D h
      obtain ⟨G, hG⟩ := hs.ans
      have er := whnf_det h' hG
      rw [e] at er
      rcases hr with ⟨d, ed, hd⟩ | ⟨hne, _⟩
      · rw [er] at ed; cases ed
        exact enough_unfold hev hs.ok (whnf_mono D (Nat.le_succ F) hd)
      · exact absurd er (hne c)
    · exact ⟨_, rfl⟩

theorem enough_force {D : Defs} {gc : Gc n} {ev : Ev n} {F} (hgc : Fair D gc) (gev : Good D ev) (hev : Enough D F ev) {u} {x : Arg n}
    {H : Heap n} {r} (hH : H.Ok D) (hx : x.In H) (h : whnf D F u (H.tm x) = some r) :
    ∃ s, force D gc ev u x H = some s := by
  cases x with
  | free i => exact ⟨_, rfl⟩
  | ref a =>
    obtain ⟨c, e⟩ := hx
    have hc := hH.cell a c e
    have et : H.tm (.ref a) = c.tm := by simp only [Heap.tm, e]
    rw [et] at h
    unfold force
    simp only [e]
    split
    · next v ev' =>
      obtain ⟨hv, hw⟩ := hc.val v ev'
      exact enough_finish hev (H := H) ⟨hH, .refl H, hv, hw⟩ h
    · obtain ⟨r', h'⟩ : ∃ r', whnf D F false c.tm = some r' := by
        cases u with
        | false => exact ⟨r, h⟩
        | true => obtain ⟨r', h', _⟩ := whnf_folded D h; exact ⟨r', h'⟩
      rw [hc.tm] at h'
      obtain ⟨s0, hs0⟩ := hev hH hc.env hc.var h'
      obtain ⟨s, hs⟩ : ∃ s, (ev false _ c.t c.ρ H).map (gc H) = some s := ⟨_, by rw [hs0]; rfl⟩
      have st := hgc.part (fun _ h => gev hH hc.env h) hs
      rw [← hc.tm] at st
      obtain ⟨c', e', t'⟩ := st.le a c e
      have hw : ∃ F, whnf D F false c'.tm = some (s.1.tm s.2) := by rw [t']; exact st.ans
      obtain ⟨ok, le⟩ := setVal_ok st.ok e' st.val hw
      simp only [hs, e', Option.bind_some]
      refine enough_finish hev (H := H) ⟨ok, st.le.trans le, st.val.mono le, ?_⟩ h
      obtain ⟨G, hG⟩ := st.ans
      exact ⟨G, by rw [hG, ← le.val st.val]⟩

theorem enough_run {D : Defs} {gc : Gc n} {ev : Ev n} {F} (hgc : Fair D gc) (gev : Good D ev) (hev : Enough D F ev) {u k} {t : Tm k}
    {ρ : Fin k → Arg n} {H : Heap n} {r} (hH : H.Ok D) (hρ : ∀ i, (ρ i).In H)
    (h : whnf D F u (t.sub (H.tms ρ)) = some r) : ∃ s, run D gc ev u t ρ H = some s := by
  cases t with
  | var i => exact enough_force hgc gev hev hH (hρ i) h
  | _ => exact hev hH hρ rfl h

theorem eval_enough {D : Defs} {gc : Gc n} (hgc : Fair D gc) : ∀ F : Nat, Enough D F (eval D gc F) := by
  intro F
  induction F with
  | zero => intro u k t ρ H r _ _ _ h; simp [whnf] at h
  | succ F ih =>
    intro u k t ρ H r hH hρ hv h
    have gd : Good D (eval D gc F) := eval_good hgc F
    cases t with
    | var i => cases hv
    | const c =>
      simp only [eval]
      split
      · next hu => subst hu; exact enough_unfold ih hH h
      · exact ⟨_, rfl⟩
    | app f a =>
      simp only [sub, whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨s0, hs0⟩ := enough_run hgc gd ih hH hρ hg
      obtain ⟨⟨w, H1⟩, hs⟩ : ∃ s, (run D gc (eval D gc F) true f ρ H).map (gc H) = some s :=
        ⟨_, by rw [hs0]; rfl⟩
      have st := hgc.part (fun _ h => good_run hgc gd hH hρ h) hs
      have hρ1 := fun i => (hρ i).mono st.le
      have e1 : H1.tms ρ = H.tms ρ := st.le.tms hρ
      obtain ⟨G, hG⟩ := st.ans
      have eg := whnf_det hg hG
      simp only [eval, hs, Option.bind_some]
      cases w with
      | lam b ρ' =>
        obtain ⟨ok, le, hx, ex⟩ := alloc_ok st.ok (t := a) hρ1
        subst eg
        simp only [Val.tm, sub_beta] at h
        refine enough_run hgc gd ih ok (in_cons hx fun i => (st.val i).mono le) (r := r) ?_
        rw [tms_cons, ex, le.tms st.val, e1]
        exact h
      | _ => exact ⟨_, rfl⟩
    | fst p =>
      simp only [sub, whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨s0, hs0⟩ := enough_run hgc gd ih hH hρ hg
      obtain ⟨⟨w, H1⟩, hs⟩ : ∃ s, (run D gc (eval D gc F) true p ρ H).map (gc H) = some s :=
        ⟨_, by rw [hs0]; rfl⟩
      have st := hgc.part (fun _ h => good_run hgc gd hH hρ h) hs
      obtain ⟨G, hG⟩ := st.ans
      have eg := whnf_det hg hG
      simp only [eval, hs, Option.bind_some]
      cases w with
      | pair a b => subst eg; exact enough_force hgc gd ih st.ok st.val.1 h
      | _ => exact ⟨_, rfl⟩
    | snd p =>
      simp only [sub, whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨s0, hs0⟩ := enough_run hgc gd ih hH hρ hg
      obtain ⟨⟨w, H1⟩, hs⟩ : ∃ s, (run D gc (eval D gc F) true p ρ H).map (gc H) = some s :=
        ⟨_, by rw [hs0]; rfl⟩
      have st := hgc.part (fun _ h => good_run hgc gd hH hρ h) hs
      obtain ⟨G, hG⟩ := st.ans
      have eg := whnf_det hg hG
      simp only [eval, hs, Option.bind_some]
      cases w with
      | pair a b => subst eg; exact enough_force hgc gd ih st.ok st.val.2 h
      | _ => exact ⟨_, rfl⟩
    | natRec z s m =>
      simp only [sub, whnf, Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨s0, hs0⟩ := enough_run hgc gd ih hH hρ hg
      obtain ⟨⟨w, H1⟩, hs⟩ : ∃ s, (run D gc (eval D gc F) true m ρ H).map (gc H) = some s :=
        ⟨_, by rw [hs0]; rfl⟩
      have st := hgc.part (fun _ h => good_run hgc gd hH hρ h) hs
      have hρ1 := fun i => (hρ i).mono st.le
      have e1 : H1.tms ρ = H.tms ρ := st.le.tms hρ
      obtain ⟨G, hG⟩ := st.ans
      have eg := whnf_det hg hG
      simp only [eval, hs, Option.bind_some]
      cases w with
      | zero =>
        subst eg
        exact enough_run hgc gd ih st.ok hρ1 (r := r) (by rw [e1]; exact h)
      | succ m' =>
        have hm : m'.In H1 := st.val
        have hc := in_cons hm hρ1
        obtain ⟨ok, le, hx, ex⟩ := alloc_ok st.ok (t := recTm z s) hc
        subst eg
        simp only [Val.tm, sub_beta2] at h
        refine enough_run hgc gd ih ok (in_cons hx fun i => (hc i).mono le) (r := r) ?_
        rw [tms_cons, ex, le.tms hc, tms_cons, rec_tm, e1]
        exact h
      | _ => exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩

/-! ## More fuel gives the same answer -/

def More (ev ev' : Ev n) : Prop := ∀ {u k} {t : Tm k} {ρ : Fin k → Arg n} {H : Heap n} {r},
  ev u k t ρ H = some r → ev' u k t ρ H = some r

theorem more_unfold {D : Defs} {gc : Gc n} {ev ev' : Ev n} (hev : More ev ev') {c} {H : Heap n} {r}
    (h : unfold D gc ev c H = some r) : unfold D gc ev' c H = some r := by
  unfold unfold at h ⊢
  split at h
  · exact h
  · split at h
    · obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hs'
      rw [hev hs]; rfl
    · exact h
theorem more_finish {D : Defs} {gc : Gc n} {ev ev' : Ev n} (hev : More ev ev') {u} {s r : Val n × Heap n}
    (h : finish D gc ev u s = some r) : finish D gc ev' u s = some r := by
  unfold finish at h ⊢
  split at h
  · exact more_unfold hev h
  · exact h
theorem more_force {D : Defs} {gc : Gc n} {ev ev' : Ev n} (hev : More ev ev') {u} {x : Arg n} {H : Heap n} {r}
    (h : force D gc ev u x H = some r) : force D gc ev' u x H = some r := by
  unfold force at h ⊢
  split at h
  · exact h
  · split at h
    · exact h
    · split at h
      · exact more_finish hev h
      · obtain ⟨s, hs', h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hs'
        obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [hev hs, hc, Option.map_some, Option.bind_some]
        exact more_finish hev h
theorem more_run {D : Defs} {gc : Gc n} {ev ev' : Ev n} (hev : More ev ev') {u k} {t : Tm k} {ρ : Fin k → Arg n}
    {H : Heap n} {r} (h : run D gc ev u t ρ H = some r) : run D gc ev' u t ρ H = some r := by
  cases t with
  | var i => exact more_force hev h
  | _ => exact hev h

theorem eval_more (D : Defs) (gc : Gc n) : ∀ G : Nat, More (eval D gc G) (eval D gc (G + 1)) := by
  intro G
  induction G with
  | zero => intro u k t ρ H r h; simp [eval] at h
  | succ G ih =>
    intro u k t ρ H r h
    have go : ∀ {f g : Val n × Heap n → Option (Val n × Heap n)} {t : Tm k},
        ((run D gc (eval D gc G) true t ρ H).map (gc H)).bind f = some r → (∀ s, f s = some r → g s = some r) →
        ((run D gc (eval D gc (G + 1)) true t ρ H).map (gc H)).bind g = some r := by
      intro f g t h hfg
      obtain ⟨s, hs', h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hs'
      rw [more_run ih hs]
      exact hfg _ h
    cases t with
    | var i => exact more_force ih h
    | const c =>
      cases u with
      | true => exact more_unfold (c := c) (H := H) (ev := eval D gc G) ih (r := r) h
      | false => exact h
    | app f a =>
      refine go h fun s h => ?_
      split at h
      · exact more_run ih h
      · exact h
    | fst p =>
      refine go h fun s h => ?_
      split at h
      · exact more_force ih h
      · exact h
    | snd p =>
      refine go h fun s h => ?_
      split at h
      · exact more_force ih h
      · exact h
    | natRec z s m =>
      refine go h fun s h => ?_
      split at h
      · exact more_run ih h
      · exact more_run ih h
      · exact h
    | _ => exact h

/-! ## The three facts -/

theorem empty_ok (D : Defs) : (⟨0, fun _ => none, fun _ => none⟩ : Heap n).Ok D :=
  { fresh := fun _ _ => rfl, cell := fun _ _ h => (nomatch h), defs := fun _ _ h => (nomatch h) }

/-- What the machine answers, substitution answers with some fuel. -/
theorem machine_sound {D : Defs} {gc : Gc n} (hgc : Fair D gc) {G u} {t r : Tm n} (h : machine D gc G u t = some r) :
    ∃ F, whnf D F u t = some r := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨F, hF⟩ := (good_run hgc (eval_good hgc G) (empty_ok D) (ρ := Arg.free) (fun _ => trivial) hs).ans
  exact ⟨F, by rw [← hF]; exact congrArg _ (sub_var t).symm⟩

/-- What substitution answers, the machine answers with the same fuel. -/
theorem machine_complete {D : Defs} {gc : Gc n} (hgc : Fair D gc) {F u} {t r : Tm n} (h : whnf D F u t = some r) :
    machine D gc F u t = some r := by
  have h' : whnf D F u (t.sub (Heap.tms (⟨0, fun _ => none, fun _ => none⟩ : Heap n) Arg.free)) = some r := by
    rw [← h]; exact congrArg _ (sub_var t)
  obtain ⟨s, hs⟩ := enough_run hgc (eval_good hgc F) (eval_enough hgc F) (empty_ok D) (ρ := Arg.free) (fun _ => trivial) h'
  have e : machine D gc F u t = some (s.1.tm s.2) := by unfold machine; rw [hs]; rfl
  obtain ⟨G, hG⟩ := machine_sound hgc e
  rw [e, whnf_det h hG]

/-- With more fuel, the machine gives the same answer. -/
theorem machine_mono {D : Defs} {gc : Gc n} {G G' u} {t r : Tm n} (hle : G ≤ G') (h : machine D gc G u t = some r) :
    machine D gc G' u t = some r := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.1 ih
    unfold machine
    rw [more_run (eval_more D gc _) hs]
    exact congrArg some e

#print axioms machine_sound
#print axioms machine_complete
#print axioms machine_mono
#print axioms fair_of_moved
