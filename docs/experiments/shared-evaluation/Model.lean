/-! # A small model of evaluation with sharing

For docs/design/shared-evaluation.md. The language has functions, pairs, numbers with recursion, and
definitions that can stay folded. `whnf` substitutes and evaluates an argument at each use, as Feijoa's
`whnfTm` does. `eval` runs a term in an environment. An argument is a cell of a table that `eval` passes
along, and it is evaluated when it is first needed. The table also keeps the values of definitions.

Before each step a collector may free cells. It is told what the steps that wait for this one still
need (`Roots`). It may also drop what a cell was before it was evaluated, or its value. When a source
turns out to be needed that was dropped, the evaluation gives up. `machine` then runs it again with
other collectors, and at last with one that drops no source.
The facts hold for each collector that is `Fair`, and `fair_of_kept` says that one is if it keeps what
the roots, the kept cells and the definitions refer to.

* `machine_complete`: what `whnf` answers, `machine` answers with the same fuel.
* `machine_sound`: what `machine` answers, `whnf` answers with some fuel.
* `machine_mono`: with more fuel, `machine` gives the same answer.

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

/-- Whether the variable `i` occurs. -/
def uses : Tm n → Fin n → Bool
  | var j, i => decide (i = j) | const _, _ => false | lam b, i => b.uses i.succ
  | app f a, i => f.uses i || a.uses i | pair a b, i => a.uses i || b.uses i
  | fst p, i => p.uses i | snd p, i => p.uses i | zero, _ => false | succ m, i => m.uses i
  | natRec z s m, i => z.uses i || s.uses i.succ.succ || m.uses i
theorem sub_congr (t : Tm m) {σ τ : Fin m → Tm n} (h : ∀ i, t.uses i = true → σ i = τ i) : t.sub σ = t.sub τ := by
  have hup : ∀ {m n} {σ τ : Fin m → Tm n} {i : Fin (m + 1)},
      (∀ j, i = j.succ → σ j = τ j) → up σ i = up τ i := by
    intro m n σ τ i h
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [up, cons_succ, h j rfl]
  induction t generalizing n with
  | var i => exact h i (decide_eq_true rfl)
  | const c => rfl
  | zero => rfl
  | lam b ih => exact congrArg _ (ih fun i hi => hup fun j e => h j (by subst e; exact hi))
  | app f a ihf iha =>
    simp only [uses, Bool.or_eq_true] at h
    simp only [sub, ihf fun i hi => h i (.inl hi), iha fun i hi => h i (.inr hi)]
  | pair f a ihf iha =>
    simp only [uses, Bool.or_eq_true] at h
    simp only [sub, ihf fun i hi => h i (.inl hi), iha fun i hi => h i (.inr hi)]
  | fst p ih => simp only [sub, ih h]
  | snd p ih => simp only [sub, ih h]
  | succ p ih => simp only [sub, ih h]
  | natRec z s m ihz ihs ihm =>
    simp only [uses, Bool.or_eq_true] at h
    simp only [sub, ihz fun i hi => h i (.inl (.inl hi)), ihm fun i hi => h i (.inr hi)]
    rw [ihs fun i hi => hup fun j e => hup fun j' e' => h j' (.inl (.inr (by subst e e'; exact hi)))]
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

/-- An argument: a variable of the ambient context, or the number of a cell. `none` takes the place
    of one that nothing reads, and is the number zero. -/
inductive Arg (n : Nat) : Type where
  | free (i : Fin n)
  | ref (a : Nat)
  | none
/-- The environment without the variables that `t` does not read. -/
def trim (t : Tm k) (ρ : Fin k → Arg n) : Fin k → Arg n := fun i => if t.uses i then ρ i else .none
/-- A value: its parts are arguments. `other` is a stuck term, already read back. -/
inductive Val (n : Nat) : Type where
  | lam {k : Nat} (b : Tm (k + 1)) (ρ : Fin k → Arg n)
  | pair (a b : Arg n)
  | zero
  | succ (m : Arg n)
  | other (t : Tm n)
/-- A term in an environment. -/
structure Src (n : Nat) : Type where
  {k : Nat}
  t : Tm k
  ρ : Fin k → Arg n
/-- `src` is what the cell was, unless it was dropped, `val` its folded value once that is known, and
    `tm` the term that it stands for. The evaluator reads `tm` only where `Mem.read` lets it. -/
structure Cell (n : Nat) : Type where
  src : Option (Src n)
  tm : Tm n
  val : Option (Val n)
structure Heap (n : Nat) : Type where
  size : Nat
  cell : Nat → Option (Cell n)
  defs : Nat → Option (Val n)

def Heap.tm (H : Heap n) : Arg n → Tm n
  | .free i => .var i
  | .ref a => match H.cell a with | some c => c.tm | none => .zero
  | .none => .zero
abbrev Heap.tms (H : Heap n) (ρ : Fin k → Arg n) : Fin k → Tm n := fun i => H.tm (ρ i)
def Val.tm (H : Heap n) : Val n → Tm n
  | .lam b ρ => .lam (b.sub (up (H.tms ρ)))
  | .pair a b => .pair (H.tm a) (H.tm b)
  | .zero => .zero
  | .succ m => .succ (H.tm m)
  | .other t => t

/-- What the steps that wait still need. -/
abbrev Roots (n : Nat) := Arg n → Prop
def Roots.env (R : Roots n) (ρ : Fin k → Arg n) : Roots n := fun x => R x ∨ ∃ i, x = ρ i
def Roots.arg (R : Roots n) (y : Arg n) : Roots n := fun x => R x ∨ x = y

/-- How the table is kept. -/
structure Mem (n : Nat) where
  /-- Free cells and drop sources. The roots stay. -/
  gc : Roots n → Heap n → Heap n
  /-- Where the next cell goes. -/
  pick : Heap n → Nat
  /-- Whether the sources that are needed to read this term back are there. -/
  read : Heap n → Tm n → Bool

def Heap.put (H : Heap n) (a : Nat) (c : Cell n) : Nat → Option (Cell n) :=
  fun b => if b = a then some c else H.cell b
/-- A new cell for `t`. A variable needs none. -/
def Heap.alloc (M : Mem n) (H : Heap n) : {k : Nat} → Tm k → (Fin k → Arg n) → Arg n × Heap n
  | _, .var i, ρ => (ρ i, H)
  | _, t, ρ => (.ref (M.pick H), ⟨H.size + M.pick H + 1,
      H.put (M.pick H) ⟨some ⟨t, trim t ρ⟩, t.sub (H.tms ρ), none⟩, H.defs⟩)
def Heap.setVal (H : Heap n) (a : Nat) (c : Cell n) (v : Val n) : Heap n :=
  ⟨H.size, H.put a { c with val := some v }, H.defs⟩
def Heap.setDef (H : Heap n) (c : Nat) (v : Val n) : Heap n :=
  ⟨H.size, H.cell, fun d => if d = c then some v else H.defs d⟩

/-- An evaluator, to be called with less fuel. -/
abbrev Ev (n : Nat) := Bool → (k : Nat) → Tm k → (Fin k → Arg n) → Roots n → Heap n → Option (Val n × Heap n)

/-- A stuck term, if it can be read back. -/
def stop (M : Mem n) (t : Tm n) (H : Heap n) : Option (Val n × Heap n) :=
  if M.read H t then some (.other t, H) else none
/-- The value of a definition, from the table if it is there. -/
def unfold (D : Defs) (ev : Ev n) (c : Nat) (R : Roots n) (H : Heap n) : Option (Val n × Heap n) :=
  match H.defs c with
  | some v => some (v, H)
  | none => match D c with
    | some t => (ev true 0 t nil R H).map fun r => (r.1, r.2.setDef c r.1)
    | none => some (.other (.const c), H)
def finish (D : Defs) (ev : Ev n) (u : Bool) (R : Roots n) (r : Val n × Heap n) : Option (Val n × Heap n) :=
  match u, r.1 with
  | true, .other (.const c) => unfold D ev c R r.2
  | _, _ => some r
/-- The value of an argument, from its cell if it is there. -/
def force (D : Defs) (ev : Ev n) (u : Bool) (x : Arg n) (R : Roots n) (H : Heap n) : Option (Val n × Heap n) :=
  match x with
  | .none => some (.zero, H)
  | .free i => some (.other (.var i), H)
  | .ref a => match H.cell a with
    | none => none
    | some c => match c.val, c.src with
      | some v, _ => finish D ev u R (v, H)
      | none, none => none
      | none, some s => (ev false _ s.t s.ρ (R.arg (.ref a)) H).bind fun r =>
          (r.2.cell a).bind fun c' => finish D ev u R (r.1, r.2.setVal a c' r.1)
/-- Evaluate `t`. A variable takes no fuel of its own, as with substitution. -/
def run (D : Defs) (ev : Ev n) (u : Bool) : {k : Nat} → Tm k → (Fin k → Arg n) → Roots n → Heap n →
    Option (Val n × Heap n)
  | _, .var i, ρ, R, H => force D ev u (ρ i) R H
  | _, t, ρ, R, H => ev u _ t ρ R H

/-- The recursor of a delayed recursive result: its number is the first variable. -/
def recTm (z : Tm k) (s : Tm (k + 2)) : Tm (k + 1) :=
  .natRec (z.ren Fin.succ) (s.ren (upr (upr Fin.succ))) (.var 0)

/-- One step. `ρ` has only what `t` reads. -/
def step (D : Defs) (M : Mem n) (ev : Ev n) (u : Bool) (t : Tm k) (ρ : Fin k → Arg n) (R : Roots n) (H : Heap n) :
    Option (Val n × Heap n) :=
  match t with
    | .var i => force D ev u (ρ i) R H
    | .const c => if u then unfold D ev c R H else some (.other (.const c), H)
    | .lam b => some (.lam b ρ, H)
    | .pair a b =>
      let x := H.alloc M a ρ
      let y := x.2.alloc M b ρ
      some (.pair x.1 y.1, y.2)
    | .zero => some (.zero, H)
    | .succ m => let x := H.alloc M m ρ; some (.succ x.1, x.2)
    | .app f a =>
      let ρ₁ := trim a ρ
      (run D ev true f ρ (R.env ρ₁) H).bind fun r => match r.1 with
      | .lam b ρ' => let x := r.2.alloc M a ρ₁; run D ev u b (cons x.1 ρ') R x.2
      | v => stop M (.app (v.tm r.2) (a.sub (r.2.tms ρ₁))) r.2
    | .fst p => (run D ev true p ρ R H).bind fun r => match r.1 with
      | .pair a _ => force D ev u a R r.2
      | v => stop M (.fst (v.tm r.2)) r.2
    | .snd p => (run D ev true p ρ R H).bind fun r => match r.1 with
      | .pair _ b => force D ev u b R r.2
      | v => stop M (.snd (v.tm r.2)) r.2
    | .natRec z s m =>
      let ρ₁ := trim (.natRec z s .zero) ρ
      (run D ev true m ρ (R.env ρ₁) H).bind fun r => match r.1 with
      | .zero => run D ev u z ρ₁ R r.2
      | .succ m =>
        let x := r.2.alloc M (recTm z s) (cons m ρ₁)
        run D ev u s (cons x.1 (cons m ρ₁)) R x.2
      | v => stop M (.natRec (z.sub (r.2.tms ρ₁)) (s.sub (up (up (r.2.tms ρ₁)))) (v.tm r.2)) r.2

def eval (D : Defs) (M : Mem n) : Nat → Ev n
  | 0, _, _, _, _, _, _ => none
  | G + 1, u, _, t, ρ, R, H =>
      step D M (eval D M G) u t (trim t ρ) R (M.gc (R.env (trim t ρ)) H)

/-- Evaluate a term with an empty table and read the value back. -/
def once (D : Defs) (M : Mem n) (G : Nat) (u : Bool) (t : Tm n) : Option (Tm n) :=
  (run D (eval D M G) u t Arg.free (fun _ => False) ⟨0, fun _ => none, fun _ => none⟩).bind fun r =>
    if M.read r.2 (r.1.tm r.2) then some (r.1.tm r.2) else none
/-- Try with each of `Ms`, which may drop sources, and then with `M`, which may not. -/
def machine (D : Defs) (M : Mem n) (G : Nat) (u : Bool) (t : Tm n) : List (Mem n) → Option (Tm n)
  | [] => once D M G u t
  | M' :: Ms => match once D M' G u t with
    | some r => some r
    | none => machine D M G u t Ms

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
  | .none => True
abbrev Ins (H : Heap n) (ρ : Fin k → Arg n) : Prop := ∀ i, (ρ i).In H
def Val.In (H : Heap n) : Val n → Prop
  | .lam _ ρ => Ins H ρ
  | .pair a b => a.In H ∧ b.In H
  | .zero => True
  | .succ m => m.In H
  | .other t => stuck t = true
def isVar : Tm n → Bool
  | .var _ => true
  | _ => false
/-- `f` says whether each cell has its source. -/
structure Cell.Ok (D : Defs) (f : Prop) (H : Heap n) (c : Cell n) : Prop where
  full : f → ∃ s, c.src = some s
  src : ∀ s, c.src = some s → isVar s.t = false ∧ Ins H s.ρ ∧ c.tm = s.t.sub (H.tms s.ρ)
  val : ∀ v, c.val = some v → v.In H ∧ ∃ F, whnf D F false c.tm = some (v.tm H)
structure Heap.Ok (D : Defs) (f : Prop) (H : Heap n) : Prop where
  fresh : ∀ a, H.size ≤ a → H.cell a = none
  cell : ∀ a c, H.cell a = some c → c.Ok D f H
  defs : ∀ c v, H.defs c = some v → v.In H ∧ ∃ F, whnf D F true (.const c) = some (v.tm H)
/-- `H'` has the roots of `H`, and they stand for the same terms. -/
def Keeps (R : Roots n) (H H' : Heap n) : Prop := ∀ x, R x → x.In H → x.In H' ∧ H'.tm x = H.tm x
/-- `H'` has all of `H`. -/
def Heap.Le (H H' : Heap n) : Prop := ∀ x : Arg n, x.In H → x.In H' ∧ H'.tm x = H.tm x

theorem Keeps.refl (R : Roots n) (H : Heap n) : Keeps R H H := fun _ _ h => ⟨h, rfl⟩
theorem Keeps.trans {R : Roots n} {H H' H'' : Heap n} (h : Keeps R H H') (h' : Keeps R H' H'') : Keeps R H H'' :=
  fun x r i => have a := h x r i; have b := h' x r a.1; ⟨b.1, b.2.trans a.2⟩
theorem Keeps.sub {R R' : Roots n} {H H' : Heap n} (h : Keeps R H H') (s : ∀ x, R' x → R x) : Keeps R' H H' :=
  fun x r => h x (s x r)
theorem Heap.Le.keeps {H H' : Heap n} (h : H.Le H') {R : Roots n} : Keeps R H H' := fun x _ => h x
theorem Heap.Le.trans {H H' H'' : Heap n} (h : H.Le H') (h' : H'.Le H'') : H.Le H'' :=
  fun x i => have a := h x i; have b := h' x a.1; ⟨b.1, b.2.trans a.2⟩
theorem le_of_cells {H H' : Heap n} (h : ∀ a c, H.cell a = some c → ∃ c', H'.cell a = some c' ∧ c'.tm = c.tm) :
    H.Le H' := by
  intro x hx
  cases x with
  | free i => exact ⟨trivial, rfl⟩
  | none => exact ⟨trivial, rfl⟩
  | ref a =>
    obtain ⟨c, e⟩ := hx; obtain ⟨c', e', t⟩ := h a c e
    exact ⟨⟨c', e'⟩, by simp only [Heap.tm, e, e', t]⟩
theorem Keeps.ins {R : Roots n} {H H' : Heap n} (h : Keeps R H H') {ρ : Fin k → Arg n} (r : ∀ i, R (ρ i))
    (hρ : Ins H ρ) : Ins H' ρ ∧ H'.tms ρ = H.tms ρ :=
  ⟨fun i => (h _ (r i) (hρ i)).1, funext fun i => (h _ (r i) (hρ i)).2⟩
theorem Heap.Le.ins {H H' : Heap n} (h : H.Le H') {ρ : Fin k → Arg n} (hρ : Ins H ρ) :
    Ins H' ρ ∧ H'.tms ρ = H.tms ρ := (h.keeps (R := fun _ => True)).ins (fun _ => trivial) hρ
/-- What a value refers to. -/
def Val.Refs (R : Roots n) : Val n → Prop
  | .lam _ ρ => ∀ i, R (ρ i)
  | .pair a b => R a ∧ R b
  | .succ m => R m
  | _ => True
theorem Keeps.val {R : Roots n} {H H' : Heap n} (h : Keeps R H H') {v : Val n} (r : v.Refs R) (hv : v.In H) :
    v.In H' ∧ v.tm H' = v.tm H := by
  cases v with
  | lam b ρ => have a := h.ins r hv; exact ⟨a.1, by simp only [Val.tm, a.2]⟩
  | pair a b =>
    have x := h _ r.1 hv.1; have y := h _ r.2 hv.2
    exact ⟨⟨x.1, y.1⟩, by simp only [Val.tm, x.2, y.2]⟩
  | zero => exact ⟨trivial, rfl⟩
  | succ m => have x := h _ r hv; exact ⟨x.1, by simp only [Val.tm, x.2]⟩
  | other t => exact ⟨hv, rfl⟩
theorem Heap.Le.val {H H' : Heap n} (h : H.Le H') {v : Val n} (hv : v.In H) : v.In H' ∧ v.tm H' = v.tm H :=
  (h.keeps (R := fun _ => True)).val (by cases v <;> simp [Val.Refs]) hv
theorem Cell.Ok.mono {D : Defs} {f} {H H' : Heap n} (h : H.Le H') {c : Cell n} (hc : c.Ok D f H) :
    c.Ok D f H' where
  full := hc.full
  src s e := by
    obtain ⟨a, b, t⟩ := hc.src s e
    have i := h.ins b
    exact ⟨a, i.1, by rw [t, i.2]⟩
  val v e := by
    obtain ⟨hv, F, hF⟩ := hc.val v e
    have i := h.val hv
    exact ⟨i.1, F, by rw [hF, i.2]⟩

theorem in_cons {H : Heap n} {x : Arg n} {ρ : Fin k → Arg n} (hx : x.In H) (hρ : Ins H ρ) : Ins H (cons x ρ) := by
  intro i; cases i using Fin.cases with | zero => exact hx | succ i => exact hρ i
theorem tms_cons (H : Heap n) (x : Arg n) (ρ : Fin k → Arg n) :
    H.tms (cons x ρ) = cons (H.tm x) (H.tms ρ) := by
  funext i; cases i using Fin.cases <;> rfl
theorem in_trim {H : Heap n} {ρ : Fin k → Arg n} (hρ : Ins H ρ) (t : Tm k) : Ins H (trim t ρ) := by
  intro i; unfold trim; split
  · exact hρ i
  · trivial
theorem sub_trim (H : Heap n) (t : Tm k) (ρ : Fin k → Arg n) : t.sub (H.tms (trim t ρ)) = t.sub (H.tms ρ) :=
  sub_congr t fun i hi => by show H.tm (trim t ρ i) = _; unfold trim; rw [hi]; rfl

/-- What a step that starts with the table `H` has to give. -/
structure Step (D : Defs) (f : Prop) (R : Roots n) (H : Heap n) (u : Bool) (t : Tm n) (r : Val n × Heap n) : Prop where
  ok : r.2.Ok D f
  keeps : Keeps R H r.2
  val : r.1.In r.2
  ans : ∃ F, whnf D F u t = some (r.1.tm r.2)

/-- The collector keeps the table right and keeps the roots, and new cells go to places that are free.
    If `f` holds, it drops no source. -/
structure Fair (D : Defs) (f : Prop) (M : Mem n) : Prop where
  gc : ∀ (R : Roots n) (H : Heap n), H.Ok D f → (M.gc R H).Ok D f ∧ Keeps R H (M.gc R H)
  pick : ∀ H : Heap n, H.Ok D f → H.cell (M.pick H) = none

/-- Never freeing anything is fair. -/
theorem fair_keep (D : Defs) (f : Prop) : Fair (n := n) D f ⟨fun _ H => H, Heap.size, fun _ _ => true⟩ where
  gc _ H h := ⟨h, .refl _ H⟩
  pick _ h := h.fresh _ (Nat.le_refl _)

theorem ite_t {X : Sort u} {p : Prop} [Decidable p] {x y : X} (h : p) : (if p then x else y) = x := by
  split
  · rfl
  · contradiction
theorem ite_f {X : Sort u} {p : Prop} [Decidable p] {x y : X} (h : ¬ p) : (if p then x else y) = y := by
  split
  · contradiction
  · rfl

theorem alloc_ok {D : Defs} {f} {M : Mem n} (hM : Fair D f M) {H : Heap n} (hH : H.Ok D f) {t : Tm k}
    {ρ : Fin k → Arg n} (hρ : Ins H ρ) : (H.alloc M t ρ).2.Ok D f ∧ H.Le (H.alloc M t ρ).2 ∧
      (H.alloc M t ρ).1.In (H.alloc M t ρ).2 ∧ (H.alloc M t ρ).2.tm (H.alloc M t ρ).1 = t.sub (H.tms ρ) := by
  have new : isVar t = false → let H' : Heap n := ⟨H.size + M.pick H + 1,
        H.put (M.pick H) ⟨some ⟨t, trim t ρ⟩, t.sub (H.tms ρ), none⟩, H.defs⟩
      H'.Ok D f ∧ H.Le H' ∧ (Arg.ref (M.pick H)).In H' ∧ H'.tm (.ref (M.pick H)) = t.sub (H.tms ρ) := by
    intro ht H'
    have hn : H.cell (M.pick H) = none := hM.pick H hH
    have le : H.Le H' := by
      refine le_of_cells fun a c e => ⟨c, ?_, rfl⟩
      show H.put _ _ a = some c
      unfold Heap.put
      split
      · next h => subst h; rw [hn] at e; cases e
      · exact e
    refine ⟨⟨?_, ?_, ?_⟩, le, ⟨_, ite_t rfl⟩, ?_⟩
    · intro a ha
      have ha : H.size + M.pick H + 1 ≤ a := ha
      show H.put _ _ a = none
      unfold Heap.put
      rw [ite_f (by omega)]
      exact hH.fresh a (by omega)
    · intro a c e
      have e : H.put _ _ a = some c := e
      unfold Heap.put at e
      split at e
      · cases e
        have i := le.ins (in_trim hρ t)
        refine ⟨fun _ => ⟨_, rfl⟩, fun s h => ?_, fun v h => by cases h⟩
        cases h
        exact ⟨ht, i.1, by rw [i.2]; exact (sub_trim H t ρ).symm⟩
      · exact (hH.cell a c e).mono le
    · intro c v e
      obtain ⟨hv, F, hF⟩ := hH.defs c v e
      have i := le.val hv
      exact ⟨i.1, F, by rw [hF, i.2]⟩
    · show (match H.put _ _ (M.pick H) with | some c => c.tm | none => .zero) = _
      simp only [Heap.put, ite_true]
  cases t with
  | var i => exact ⟨hH, fun _ h => ⟨h, rfl⟩, hρ i, rfl⟩
  | _ => exact new rfl

theorem setVal_ok {D : Defs} {f} {H : Heap n} (hH : H.Ok D f) {a : Nat} {c : Cell n} {v : Val n}
    (e : H.cell a = some c) (hv : v.In H) (hw : ∃ F, whnf D F false c.tm = some (v.tm H)) :
    (H.setVal a c v).Ok D f ∧ H.Le (H.setVal a c v) := by
  have le : H.Le (H.setVal a c v) := by
    refine le_of_cells fun b d h => ?_
    by_cases hb : b = a
    · subst hb; rw [e] at h; cases h; exact ⟨_, ite_t rfl, rfl⟩
    · exact ⟨d, (ite_f hb).trans h, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, le⟩
  · intro b hb
    have hb' := hH.fresh b hb
    refine (ite_f fun h => ?_).trans hb'
    subst h; rw [e] at hb'; cases hb'
  · intro b d h
    have h : H.put a _ b = some d := h
    unfold Heap.put at h
    split at h
    · cases h
      have hc := (hH.cell a c e).mono le
      refine ⟨hc.full, hc.src, fun w h => ?_⟩
      cases h
      obtain ⟨F, hF⟩ := hw
      have i := le.val hv
      exact ⟨i.1, F, by rw [← i.2] at hF; exact hF⟩
    · exact (hH.cell b d h).mono le
  · intro d w h
    obtain ⟨hw, F, hF⟩ := hH.defs d w h
    have i := le.val hw
    exact ⟨i.1, F, by rw [hF, i.2]⟩

theorem setDef_ok {D : Defs} {f} {H : Heap n} (hH : H.Ok D f) {c : Nat} {v : Val n} (hv : v.In H)
    (hw : ∃ F, whnf D F true (.const c) = some (v.tm H)) :
    (H.setDef c v).Ok D f ∧ H.Le (H.setDef c v) := by
  have le : H.Le (H.setDef c v) := le_of_cells fun a c h => ⟨c, h, rfl⟩
  refine ⟨⟨hH.fresh, fun a d h => (hH.cell a d h).mono le, ?_⟩, le⟩
  intro d w h
  have h : (if d = c then some v else H.defs d) = some w := h
  split at h
  · next e =>
    cases h; subst e
    obtain ⟨F, hF⟩ := hw
    have i := le.val hv
    exact ⟨i.1, F, by rw [hF, i.2]⟩
  · obtain ⟨hw, F, hF⟩ := hH.defs d w h
    have i := le.val hw
    exact ⟨i.1, F, by rw [hF, i.2]⟩

/-! ## Freeing cells -/

/-- `H'` has the cells of `H` that are in `L`, at the same places. `L` has the roots, and what a cell in
    `L` or a definition refers to. A cell may lose its value, and its source if `f` does not hold. -/
structure Kept (f : Prop) (R : Roots n) (H H' : Heap n) (L : Roots n) : Prop where
  roots : ∀ x, R x → L x
  cells : ∀ a c', H'.cell a = some c' → ∃ c, L (.ref a) ∧ H.cell a = some c ∧ c'.tm = c.tm ∧
    (c'.val = c.val ∨ c'.val = none) ∧    (c'.src = c.src ∨ ¬ f ∧ c'.src = none)
  live : ∀ a c, L (.ref a) → H.cell a = some c → ∃ c', H'.cell a = some c' ∧
    (∀ s, c'.src = some s → ∀ i, L (s.ρ i)) ∧ ∀ v, c'.val = some v → v.Refs L
  size : ∀ a, H'.size ≤ a → H'.cell a = none
  defs : H'.defs = H.defs ∧ ∀ c v, H.defs c = some v → v.Refs L

theorem gc_of_kept {D : Defs} {f} {R : Roots n} {H H' : Heap n} {L : Roots n} (k : Kept f R H H' L) (hH : H.Ok D f) :
    H'.Ok D f ∧ Keeps R H H' := by
  have ks : Keeps L H H' := by
    intro x hl hx
    cases x with
    | free i => exact ⟨trivial, rfl⟩
    | none => exact ⟨trivial, rfl⟩
    | ref a =>
      obtain ⟨c, e⟩ := hx
      obtain ⟨c', e', _⟩ := k.live a c hl e
      obtain ⟨c1, _, e1, t, _⟩ := k.cells a c' e'
      rw [e] at e1; cases e1
      exact ⟨⟨c', e'⟩, by simp only [Heap.tm, e, e', t]⟩
  refine ⟨⟨k.size, ?_, ?_⟩, ks.sub k.roots⟩
  · intro a c' e'
    obtain ⟨c, hl, e, t, ev, es⟩ := k.cells a c' e'
    obtain ⟨c1, e1, ls, lv⟩ := k.live a c hl e
    rw [e'] at e1; cases e1
    have hc := hH.cell a c e
    refine ⟨fun hf => ?_, fun s h => ?_, fun v h => ?_⟩
    · rcases es with es | es
      · rw [es]; exact hc.full hf
      · exact absurd hf es.1
    · have h' : c.src = some s := by
        rcases es with es | es
        · rw [← es]; exact h
        · rw [es.2] at h; cases h
      obtain ⟨x, y, z⟩ := hc.src s h'
      have i := ks.ins (ls s h) y
      exact ⟨x, i.1, by rw [t, z, i.2]⟩
    · have h' : c.val = some v := by
        rcases ev with ev | ev
        · rw [← ev]; exact h
        · rw [ev] at h; cases h
      obtain ⟨hv, F, hF⟩ := hc.val v h'
      have i := ks.val (lv v h) hv
      exact ⟨i.1, F, by rw [t, hF, i.2]⟩
  · intro c v h
    rw [k.defs.1] at h
    obtain ⟨hv, F, hF⟩ := hH.defs c v h
    have i := ks.val (k.defs.2 c v h) hv
    exact ⟨i.1, F, by rw [hF, i.2]⟩

theorem fair_of_kept {D : Defs} {f} {M : Mem n} (h : ∀ R H, ∃ L, Kept f R H (M.gc R H) L)
    (h' : ∀ H : Heap n, H.Ok D f → H.cell (M.pick H) = none) : Fair D f M where
  gc R H hH := by obtain ⟨L, k⟩ := h R H; exact gc_of_kept k hH
  pick := h'

/-! ## First direction: what the machine answers, substitution answers -/

def Good (D : Defs) (f : Prop) (ev : Ev n) : Prop := ∀ {u k} {t : Tm k} {ρ : Fin k → Arg n} {R : Roots n} {H : Heap n} {r},
  H.Ok D f → Ins H ρ → ev u k t ρ R H = some r → Step D f R H u (t.sub (H.tms ρ)) r

theorem Step.weaken {D : Defs} {f} {R R' : Roots n} {H : Heap n} {u t r} (h : Step D f R H u t r)
    (s : ∀ x, R' x → R x) : Step D f R' H u t r := ⟨h.ok, h.keeps.sub s, h.val, h.ans⟩

theorem good_unfold {D : Defs} {f} {ev : Ev n} (hev : Good D f ev) {c} {R : Roots n} {H : Heap n} {r} (hH : H.Ok D f)
    (h : unfold D ev c R H = some r) : Step D f R H true (.const c) r := by
  unfold unfold at h
  split at h
  · next v e => cases h; exact ⟨hH, .refl R H, (hH.defs c v e).1, (hH.defs c v e).2⟩
  · split at h
    · next t e =>
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      have st := hev hH (fun i => i.elim0) hs
      obtain ⟨F, hF⟩ := st.ans
      rw [sub_nil] at hF
      have hw : ∃ F, whnf D F true (.const c) = some (s.1.tm s.2) :=
        ⟨F + 1, by simp only [whnf, e]; exact hF⟩
      obtain ⟨ok, le⟩ := setDef_ok st.ok st.val hw
      obtain ⟨G, hG⟩ := hw
      have i := le.val st.val
      exact ⟨ok, st.keeps.trans le.keeps, i.1, G, by rw [hG, ← i.2]⟩
    · next e => cases h; exact ⟨hH, .refl R H, rfl, 1, by simp [whnf, e, Val.tm]⟩

theorem good_finish {D : Defs} {f} {ev : Ev n} (hev : Good D f ev) {R : Roots n} {H : Heap n} {t : Tm n} {s r}
    (hs : Step D f R H false t s) {u} (h : finish D ev u R s = some r) : Step D f R H u t r := by
  obtain ⟨F, hF⟩ := hs.ans
  cases u with
  | false => cases h; exact hs
  | true =>
    unfold finish at h
    split at h
    · next c _ e =>
      have st := good_unfold hev hs.ok h
      obtain ⟨G, hG⟩ := st.ans
      rw [e] at hF
      exact ⟨st.ok, hs.keeps.trans st.keeps, st.val, (whnf_unfold D hF).1 hG ⟨c, rfl⟩⟩
    · next hne =>
      cases h
      refine ⟨hs.ok, hs.keeps, hs.val, (whnf_unfold D hF).2 fun c hc => ?_⟩
      cases e : s.1 with
      | other t => rw [e] at hc; exact hne c rfl (by rw [e]; exact congrArg _ hc)
      | _ => rw [e] at hc; simp [Val.tm] at hc

/-- Writing the value of a cell. -/
theorem set_step {D : Defs} {f} {R : Roots n} {H : Heap n} {a : Nat} {c c' : Cell n} {s : Val n × Heap n}
    (e : H.cell a = some c) (st : Step D f (R.arg (.ref a)) H false c.tm s) (e' : s.2.cell a = some c') :
    Step D f R H false c.tm (s.1, s.2.setVal a c' s.1) := by
  have k := st.keeps (.ref a) (.inr rfl) ⟨c, e⟩
  have td : c'.tm = c.tm := by have := k.2; simpa only [Heap.tm, e, e'] using this
  obtain ⟨ok, le⟩ := setVal_ok st.ok e' st.val (by rw [td]; exact st.ans)
  obtain ⟨F, hF⟩ := st.ans
  have i := le.val st.val
  exact ⟨ok, (st.keeps.sub fun _ => .inl).trans le.keeps, i.1, F, by rw [hF, ← i.2]⟩

theorem good_force {D : Defs} {f} {ev : Ev n} (hev : Good D f ev) {u} {x : Arg n} {R : Roots n} {H : Heap n} {r}
    (hH : H.Ok D f) (h : force D ev u x R H = some r) : Step D f R H u (H.tm x) r := by
  unfold force at h
  split at h
  · cases h; exact ⟨hH, .refl R H, trivial, 1, rfl⟩
  · cases h; exact ⟨hH, .refl R H, rfl, 1, rfl⟩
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
        exact good_finish hev ⟨hH, .refl R H, hv, hw⟩ h
      · cases h
      · next s0 _ es =>
        obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c', e', h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, hi, ht⟩ := hc.src s0 es
        have st := hev hH hi hs
        rw [← ht] at st
        exact good_finish hev (set_step e st e') h

theorem good_run {D : Defs} {f} {ev : Ev n} (hev : Good D f ev) {u k} {t : Tm k} {ρ : Fin k → Arg n}
    {R : Roots n} {H : Heap n} {r} (hH : H.Ok D f) (hρ : Ins H ρ) (h : run D ev u t ρ R H = some r) :
    Step D f R H u (t.sub (H.tms ρ)) r := by
  cases t with
  | var i => exact good_force hev hH h
  | _ => exact hev hH hρ h

/-- The term of the delayed recursive result. -/
theorem rec_tm (z : Tm k) (s : Tm (k + 2)) (m : Tm n) (σ : Fin k → Tm n) :
    (recTm z s).sub (cons m σ) = .natRec (z.sub σ) (s.sub (up (up σ))) m := by
  simp only [recTm, sub, sub_ren, cons_zero, cons_succ]
  congr 2; funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Step.then {D : Defs} {f} {R : Roots n} {H : Heap n} {u v} {t t' t'' : Tm n} {s r : Val n × Heap n}
    (hs : Step D f R H u t s) (hr : Step D f R s.2 v t' r)
    (hw : ∀ {F G}, whnf D F u t = some (s.1.tm s.2) → whnf D G v t' = some (r.1.tm r.2) →
      whnf D (max F G + 1) v t'' = some (r.1.tm r.2)) : Step D f R H v t'' r := by
  obtain ⟨F, hF⟩ := hs.ans
  obtain ⟨G, hG⟩ := hr.ans
  exact ⟨hr.ok, hs.keeps.trans hr.keeps, hr.val, _, hw hF hG⟩

theorem good_stop {D : Defs} {f} {M : Mem n} {R : Roots n} {H H1 : Heap n} {u} {t t' : Tm n} {r}
    (ok : H1.Ok D f) (k : Keeps R H H1) (st : stuck t' = true) (hw : ∃ F, whnf D F u t = some t')
    (h : stop M t' H1 = some r) : Step D f R H u t r := by
  unfold stop at h
  split at h
  · cases h; exact ⟨ok, k, st, hw⟩
  · cases h

theorem step_good {D : Defs} {f} {M : Mem n} (hM : Fair D f M) {ev : Ev n} (ih : Good D f ev) {u k} {t : Tm k}
    {ρ : Fin k → Arg n} {R : Roots n} {H : Heap n} {r} (hH : H.Ok D f) (hρ : Ins H ρ)
    (h : step D M ev u t ρ R H = some r) : Step D f R H u (t.sub (H.tms ρ)) r := by
  have L : ∀ {F G u} {t r : Tm n}, whnf D F u t = some r → whnf D (max F G) u t = some r :=
    fun h => whnf_mono D (Nat.le_max_left _ _) h
  have Rt : ∀ {F G u} {t r : Tm n}, whnf D G u t = some r → whnf D (max F G) u t = some r :=
    fun h => whnf_mono D (Nat.le_max_right _ _) h
  cases t with
  | var i => exact good_force ih hH h
  | const c =>
    simp only [step] at h
    split at h
    · next hu => subst hu; exact good_unfold ih hH h
    · next hu =>
      cases h
      exact ⟨hH, .refl R H, rfl, 1, by cases u <;> simp_all [sub, whnf, Val.tm]⟩
  | lam b => cases h; exact ⟨hH, .refl R H, hρ, 1, rfl⟩
  | pair a b =>
    cases h
    obtain ⟨ok, le, hx, ex⟩ := alloc_ok hM hH (t := a) hρ
    have i := le.ins hρ
    obtain ⟨ok', le', hy, ey⟩ := alloc_ok hM ok (t := b) i.1
    have j := le' _ hx
    refine ⟨ok', (le.trans le').keeps, ⟨j.1, hy⟩, 1, ?_⟩
    simp only [sub, whnf, Val.tm, j.2, ex, ey, i.2]
  | zero => cases h; exact ⟨hH, .refl R H, trivial, 1, rfl⟩
  | succ m =>
    cases h
    obtain ⟨ok, le, hx, ex⟩ := alloc_ok hM hH (t := m) hρ
    exact ⟨ok, le.keeps, hx, 1, by simp only [sub, whnf, Val.tm, ex]⟩
  | app g a =>
    obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have st := good_run ih hH hρ hs
    have i := st.keeps.ins (ρ := trim a ρ) (fun i => .inr ⟨i, rfl⟩) (in_trim hρ a)
    have st := st.weaken (R' := R) fun _ => .inl
    have ea : a.sub (H1.tms (trim a ρ)) = a.sub (H.tms ρ) := by rw [i.2, sub_trim]
    cases w with
    | lam b ρ' =>
      obtain ⟨ok, le, hx, ex⟩ := alloc_ok hM st.ok (t := a) i.1
      have j := le.ins st.val
      have st' := good_run ih ok (in_cons hx j.1) h
      refine st.then ⟨st'.ok, le.keeps.trans st'.keeps, st'.val, st'.ans⟩ fun hF hG => ?_
      rw [tms_cons, ex, j.2, ea] at hG
      simp only [sub, whnf, L hF, Val.tm, Option.bind_some, sub_beta]
      exact Rt hG
    | other t =>
      obtain ⟨F, hF⟩ := st.ans
      have ht : stuck t = true := st.val
      refine good_stop st.ok st.keeps rfl ⟨F + 1, ?_⟩ h
      simp only [sub, whnf, hF, Option.bind_some, Val.tm, ea]
      cases t <;> simp_all [stuck]
    | _ =>
      obtain ⟨F, hF⟩ := st.ans
      exact good_stop st.ok st.keeps rfl ⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm, ea]⟩ h
  | fst p =>
    obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have st := good_run ih hH hρ hs
    cases w with
    | pair a b =>
      refine st.then (good_force ih st.ok h) fun hF hG => ?_
      simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
      exact Rt hG
    | other t =>
      obtain ⟨F, hF⟩ := st.ans
      have ht : stuck t = true := st.val
      refine good_stop st.ok st.keeps rfl ⟨F + 1, ?_⟩ h
      simp only [sub, whnf, hF, Option.bind_some, Val.tm]
      cases t <;> simp_all [stuck]
    | _ =>
      obtain ⟨F, hF⟩ := st.ans
      exact good_stop st.ok st.keeps rfl ⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩ h
  | snd p =>
    obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have st := good_run ih hH hρ hs
    cases w with
    | pair a b =>
      refine st.then (good_force ih st.ok h) fun hF hG => ?_
      simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
      exact Rt hG
    | other t =>
      obtain ⟨F, hF⟩ := st.ans
      have ht : stuck t = true := st.val
      refine good_stop st.ok st.keeps rfl ⟨F + 1, ?_⟩ h
      simp only [sub, whnf, hF, Option.bind_some, Val.tm]
      cases t <;> simp_all [stuck]
    | _ =>
      obtain ⟨F, hF⟩ := st.ans
      exact good_stop st.ok st.keeps rfl ⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm]⟩ h
  | natRec z s m =>
    obtain ⟨⟨w, H1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have st := good_run ih hH hρ hs
    have i := st.keeps.ins (ρ := trim (.natRec z s .zero) ρ) (fun i => .inr ⟨i, rfl⟩) (in_trim hρ _)
    have st := st.weaken (R' := R) fun _ => .inl
    obtain ⟨ez, es⟩ : z.sub (H1.tms (trim (.natRec z s .zero) ρ)) = z.sub (H.tms ρ) ∧
        s.sub (up (up (H1.tms (trim (.natRec z s .zero) ρ)))) = s.sub (up (up (H.tms ρ))) := by
      have := sub_trim H (.natRec z s .zero) ρ
      simp only [sub, natRec.injEq, and_true] at this
      rw [i.2]; exact this
    cases w with
    | zero =>
      refine st.then (good_run ih st.ok i.1 h) fun hF hG => ?_
      rw [ez] at hG
      simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
      exact Rt hG
    | succ m' =>
      have hc := in_cons (x := m') st.val i.1
      obtain ⟨ok, le, hx, ex⟩ := alloc_ok hM st.ok (t := recTm z s) hc
      have j := le.ins hc
      have st' := good_run ih ok (in_cons hx j.1) h
      refine st.then ⟨st'.ok, le.keeps.trans st'.keeps, st'.val, st'.ans⟩ fun hF hG => ?_
      rw [tms_cons, ex, j.2, tms_cons, rec_tm, ← sub_beta2, ez, es] at hG
      simp only [sub, whnf, L hF, Val.tm, Option.bind_some]
      exact Rt hG
    | other t =>
      obtain ⟨F, hF⟩ := st.ans
      have ht : stuck t = true := st.val
      refine good_stop st.ok st.keeps rfl ⟨F + 1, ?_⟩ h
      simp only [sub, whnf, hF, Option.bind_some, Val.tm, ez, es]
      cases t <;> simp_all [stuck]
    | _ =>
      obtain ⟨F, hF⟩ := st.ans
      exact good_stop st.ok st.keeps rfl
        ⟨F + 1, by simp only [sub, whnf, hF, Option.bind_some, Val.tm, ez, es]⟩ h

/-- Cleaning up before a step. -/
theorem gc_step {D : Defs} {f} {M : Mem n} (hM : Fair D f M) {R : Roots n} {H : Heap n} (hH : H.Ok D f)
    {t : Tm k} {ρ : Fin k → Arg n} (hρ : Ins H ρ) :
    let H' := M.gc (R.env (trim t ρ)) H
    H'.Ok D f ∧ Keeps R H H' ∧ Ins H' (trim t ρ) ∧ t.sub (H'.tms (trim t ρ)) = t.sub (H.tms ρ) := by
  obtain ⟨ok, ks⟩ := hM.gc (R.env (trim t ρ)) H hH
  have i := ks.ins (ρ := trim t ρ) (fun i => .inr ⟨i, rfl⟩) (in_trim hρ t)
  exact ⟨ok, ks.sub fun _ => .inl, i.1, by rw [i.2, sub_trim]⟩

theorem eval_good {D : Defs} {f} {M : Mem n} (hM : Fair D f M) : ∀ G : Nat, Good D f (eval D M G) := by
  intro G
  induction G with
  | zero => intro u k t ρ R H r _ _ h; simp [eval] at h
  | succ G ih =>
    intro u k t ρ R H r hH hρ h
    obtain ⟨ok, ks, hi, et⟩ := gc_step (R := R) hM hH (t := t) hρ
    have st := step_good hM ih ok hi h
    rw [et] at st
    exact ⟨st.ok, ks.trans st.keeps, st.val, st.ans⟩

/-! ## Second direction: what substitution answers, the machine answers with the same fuel -/

def Enough (D : Defs) (F : Nat) (ev : Ev n) : Prop :=
  ∀ {u k} {t : Tm k} {ρ : Fin k → Arg n} {R : Roots n} {H : Heap n} {r}, H.Ok D True → Ins H ρ →
    isVar t = false → whnf D F u (t.sub (H.tms ρ)) = some r → ∃ s, ev u k t ρ R H = some s

theorem enough_unfold {D : Defs} {ev : Ev n} {F} (hev : Enough D F ev) {c} {R : Roots n} {H : Heap n} {r}
    (hH : H.Ok D True) (h : whnf D (F + 1) true (.const c : Tm n) = some r) :
    ∃ s, unfold D ev c R H = some s := by
  unfold unfold
  split
  · exact ⟨_, rfl⟩
  · split
    · next t e =>
      simp only [whnf, e] at h
      rw [← sub_nil t (H.tms nil)] at h
      obtain ⟨s, hs⟩ := hev (R := R) hH (fun i => i.elim0) (by cases t <;> first | rfl | next i => exact i.elim0) h
      exact ⟨_, by rw [hs]; rfl⟩
    · exact ⟨_, rfl⟩

/-- `s` is a folded value of `t`, found by the machine. -/
theorem enough_finish {D : Defs} {ev : Ev n} {F} (hev : Enough D F ev) {R : Roots n} {H : Heap n} {t : Tm n} {s u r}
    (hs : Step D True R H false t s) (h : whnf D F u t = some r) : ∃ s', finish D ev u R s = some s' := by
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

theorem enough_force {D : Defs} {ev : Ev n} {F} (gev : Good D True ev) (hev : Enough D F ev) {u} {x : Arg n}
    {R : Roots n} {H : Heap n} {r} (hH : H.Ok D True) (hx : x.In H) (h : whnf D F u (H.tm x) = some r) :
    ∃ s, force D ev u x R H = some s := by
  cases x with
  | none => exact ⟨_, rfl⟩
  | free i => exact ⟨_, rfl⟩
  | ref a =>
    obtain ⟨c, e⟩ := hx
    have hc := hH.cell a c e
    have et : H.tm (.ref a) = c.tm := by simp only [Heap.tm, e]
    rw [et] at h
    unfold force
    simp only [e]
    obtain ⟨s0, es⟩ := hc.full trivial
    cases ev' : c.val with
    | some v =>
      obtain ⟨hv, hw⟩ := hc.val v ev'
      exact enough_finish hev (H := H) ⟨hH, .refl R H, hv, hw⟩ h
    | none =>
      obtain ⟨r', h'⟩ : ∃ r', whnf D F false c.tm = some r' := by
        cases u with
        | false => exact ⟨r, h⟩
        | true => obtain ⟨r', h', _⟩ := whnf_folded D h; exact ⟨r', h'⟩
      obtain ⟨hv, hi, ht⟩ := hc.src s0 es
      rw [ht] at h'
      obtain ⟨s, hs⟩ := hev (R := R.arg (.ref a)) hH hi hv h'
      have st := gev hH hi hs
      rw [← ht] at st
      obtain ⟨c', e'⟩ := (st.keeps (.ref a) (.inr rfl) ⟨c, e⟩).1
      simp only [es, hs, e', Option.bind_some]
      exact enough_finish hev (set_step e st e') h

theorem enough_run {D : Defs} {ev : Ev n} {F} (gev : Good D True ev) (hev : Enough D F ev) {u k} {t : Tm k}
    {ρ : Fin k → Arg n} {R : Roots n} {H : Heap n} {r} (hH : H.Ok D True) (hρ : Ins H ρ)
    (h : whnf D F u (t.sub (H.tms ρ)) = some r) : ∃ s, run D ev u t ρ R H = some s := by
  cases t with
  | var i => exact enough_force gev hev hH (hρ i) h
  | _ => exact hev hH hρ rfl h

theorem enough_stop {M : Mem n} (hr : ∀ H t, M.read H t = true) (t : Tm n) (H : Heap n) : ∃ s, stop M t H = some s :=
  ⟨_, by unfold stop; rw [hr]; rfl⟩

theorem step_enough {D : Defs} {M : Mem n} (hM : Fair D True M) (hr : ∀ H t, M.read H t = true) {ev : Ev n} {F}
    (gd : Good D True ev) (ih : Enough D F ev) {u k} {t : Tm k} {ρ : Fin k → Arg n} {R : Roots n} {H : Heap n} {r}
    (hH : H.Ok D True) (hρ : Ins H ρ) (hv : isVar t = false) (h : whnf D (F + 1) u (t.sub (H.tms ρ)) = some r) :
    ∃ s, step D M ev u t ρ R H = some s := by
  cases t with
  | var i => cases hv
  | const c =>
    simp only [step]
    split
    · next hu => subst hu; exact enough_unfold ih hH h
    · exact ⟨_, rfl⟩
  | app g a =>
    simp only [sub, whnf, Option.bind_eq_some_iff] at h
    obtain ⟨g', hg, h⟩ := h
    obtain ⟨⟨w, H1⟩, hs⟩ := enough_run (R := R.env (trim a ρ)) gd ih hH hρ hg
    have st := good_run gd hH hρ hs
    have i := st.keeps.ins (ρ := trim a ρ) (fun i => .inr ⟨i, rfl⟩) (in_trim hρ a)
    obtain ⟨G, hG⟩ := st.ans
    have eg := whnf_det hg hG
    simp only [step, hs, Option.bind_some]
    cases w with
    | lam b ρ' =>
      obtain ⟨ok, le, hx, ex⟩ := alloc_ok hM st.ok (t := a) i.1
      have j := le.ins st.val
      subst eg
      simp only [Val.tm, sub_beta] at h
      refine enough_run gd ih ok (in_cons hx j.1) (r := r) ?_
      rw [tms_cons, ex, j.2, i.2, sub_trim]
      exact h
    | _ => exact enough_stop hr _ _
  | fst p =>
    simp only [sub, whnf, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨⟨w, H1⟩, hs⟩ := enough_run (R := R) gd ih hH hρ hg
    have st := good_run gd hH hρ hs
    obtain ⟨G, hG⟩ := st.ans
    have eg := whnf_det hg hG
    simp only [step, hs, Option.bind_some]
    cases w with
    | pair a b => subst eg; exact enough_force gd ih st.ok st.val.1 h
    | _ => exact enough_stop hr _ _
  | snd p =>
    simp only [sub, whnf, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨⟨w, H1⟩, hs⟩ := enough_run (R := R) gd ih hH hρ hg
    have st := good_run gd hH hρ hs
    obtain ⟨G, hG⟩ := st.ans
    have eg := whnf_det hg hG
    simp only [step, hs, Option.bind_some]
    cases w with
    | pair a b => subst eg; exact enough_force gd ih st.ok st.val.2 h
    | _ => exact enough_stop hr _ _
  | natRec z s m =>
    simp only [sub, whnf, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨⟨w, H1⟩, hs⟩ := enough_run (R := R.env (trim (.natRec z s .zero) ρ)) gd ih hH hρ hg
    have st := good_run gd hH hρ hs
    have i := st.keeps.ins (ρ := trim (.natRec z s .zero) ρ) (fun i => .inr ⟨i, rfl⟩) (in_trim hρ _)
    obtain ⟨ez, es⟩ : z.sub (H1.tms (trim (.natRec z s .zero) ρ)) = z.sub (H.tms ρ) ∧
        s.sub (up (up (H1.tms (trim (.natRec z s .zero) ρ)))) = s.sub (up (up (H.tms ρ))) := by
      have := sub_trim H (.natRec z s .zero) ρ
      simp only [sub, natRec.injEq, and_true] at this
      rw [i.2]; exact this
    obtain ⟨G, hG⟩ := st.ans
    have eg := whnf_det hg hG
    simp only [step, hs, Option.bind_some]
    cases w with
    | zero =>
      subst eg
      exact enough_run gd ih st.ok i.1 (r := r) (by rw [ez]; exact h)
    | succ m' =>
      have hc := in_cons (x := m') st.val i.1
      obtain ⟨ok, le, hx, ex⟩ := alloc_ok hM st.ok (t := recTm z s) hc
      have j := le.ins hc
      subst eg
      simp only [Val.tm] at h
      refine enough_run gd ih ok (in_cons hx j.1) (r := r) ?_
      rw [tms_cons, ex, j.2, tms_cons, rec_tm, ← sub_beta2, ez, es]
      exact h
    | _ => exact enough_stop hr _ _
  | _ => exact ⟨_, rfl⟩

theorem eval_enough {D : Defs} {M : Mem n} (hM : Fair D True M) (hr : ∀ H t, M.read H t = true) :
    ∀ F : Nat, Enough D F (eval D M F) := by
  intro F
  induction F with
  | zero => intro u k t ρ R H r _ _ _ h; simp [whnf] at h
  | succ F ih =>
    intro u k t ρ R H r hH hρ hv h
    obtain ⟨ok, _, hi, et⟩ := gc_step (R := R) hM hH (t := t) hρ
    exact step_enough hM hr (eval_good hM F) ih ok hi hv (r := r) (by rw [et]; exact h)

/-! ## More fuel gives the same answer -/

def More (ev ev' : Ev n) : Prop := ∀ {u k} {t : Tm k} {ρ : Fin k → Arg n} {R : Roots n} {H : Heap n} {r},
  ev u k t ρ R H = some r → ev' u k t ρ R H = some r

theorem more_unfold {D : Defs} {ev ev' : Ev n} (hev : More ev ev') {c} {R : Roots n} {H : Heap n} {r}
    (h : unfold D ev c R H = some r) : unfold D ev' c R H = some r := by
  unfold unfold at h ⊢
  split at h
  · exact h
  · split at h
    · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [hev hs]; rfl
    · exact h
theorem more_finish {D : Defs} {ev ev' : Ev n} (hev : More ev ev') {u} {R : Roots n} {s r : Val n × Heap n}
    (h : finish D ev u R s = some r) : finish D ev' u R s = some r := by
  unfold finish at h ⊢
  split at h
  · exact more_unfold hev h
  · exact h
theorem more_force {D : Defs} {ev ev' : Ev n} (hev : More ev ev') {u} {x : Arg n} {R : Roots n} {H : Heap n} {r}
    (h : force D ev u x R H = some r) : force D ev' u x R H = some r := by
  unfold force at h ⊢
  split at h
  · exact h
  · exact h
  · split at h
    · exact h
    · split at h
      · exact more_finish hev h
      · exact h
      · obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [hev hs, hc, Option.bind_some]
        exact more_finish hev h
theorem more_run {D : Defs} {ev ev' : Ev n} (hev : More ev ev') {u k} {t : Tm k} {ρ : Fin k → Arg n}
    {R : Roots n} {H : Heap n} {r} (h : run D ev u t ρ R H = some r) : run D ev' u t ρ R H = some r := by
  cases t with
  | var i => exact more_force hev h
  | _ => exact hev h

theorem step_more {D : Defs} {M : Mem n} {ev ev' : Ev n} (ih : More ev ev') {u k} {t : Tm k} {ρ : Fin k → Arg n}
    {R : Roots n} {H : Heap n} {r} (h : step D M ev u t ρ R H = some r) : step D M ev' u t ρ R H = some r := by
  have go : ∀ {f g : Val n × Heap n → Option (Val n × Heap n)} {t : Tm k} {R : Roots n},
      (run D ev true t ρ R H).bind f = some r → (∀ s, f s = some r → g s = some r) →
      (run D ev' true t ρ R H).bind g = some r := by
    intro f g t R h hfg
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    rw [more_run ih hs]
    exact hfg _ h
  cases t with
  | var i => exact more_force ih h
  | const c =>
    cases u with
    | true => exact more_unfold (c := c) (R := R) (H := H) (ev := ev) ih (r := r) h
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

theorem eval_more (D : Defs) (M : Mem n) : ∀ G : Nat, More (eval D M G) (eval D M (G + 1)) := by
  intro G
  induction G with
  | zero => intro u k t ρ R H r h; simp [eval] at h
  | succ G ih => intro u k t ρ R H r h; exact step_more ih h

/-! ## The three facts -/

theorem empty_ok (D : Defs) (f : Prop) : (⟨0, fun _ => none, fun _ => none⟩ : Heap n).Ok D f :=
  { fresh := fun _ _ => rfl, cell := fun _ _ h => (nomatch h), defs := fun _ _ h => (nomatch h) }

theorem once_sound {D : Defs} {f} {M : Mem n} (hM : Fair D f M) {G u} {t r : Tm n} (h : once D M G u t = some r) :
    ∃ F, whnf D F u t = some r := by
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
    obtain ⟨F, hF⟩ := (good_run (eval_good hM G) (empty_ok D f) (ρ := Arg.free) (fun _ => trivial) hs).ans
    exact ⟨F, by rw [← hF]; exact congrArg _ (sub_var t).symm⟩
  · cases h
theorem once_complete {D : Defs} {M : Mem n} (hM : Fair D True M) (hr : ∀ H t, M.read H t = true) {F u} {t r : Tm n}
    (h : whnf D F u t = some r) : once D M F u t = some r := by
  have h' : whnf D F u (t.sub (Heap.tms (⟨0, fun _ => none, fun _ => none⟩ : Heap n) Arg.free)) = some r := by
    rw [← h]; exact congrArg _ (sub_var t)
  obtain ⟨s, hs⟩ := enough_run (R := fun _ => False) (eval_good hM F) (eval_enough hM hr F) (empty_ok D True)
    (ρ := Arg.free) (fun _ => trivial) h'
  have e : once D M F u t = some (s.1.tm s.2) := by unfold once; rw [hs, Option.bind_some, hr]; rfl
  obtain ⟨G, hG⟩ := once_sound hM e
  rw [e, whnf_det h hG]
theorem once_mono {D : Defs} {M : Mem n} {G G' u} {t r : Tm n} (hle : G ≤ G') (h : once D M G u t = some r) :
    once D M G' u t = some r := by
  induction hle with
  | refl => exact h
  | step _ ih =>
    obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.1 ih
    unfold once
    rw [more_run (eval_more D M _) hs]
    exact e

/-- What the machine answers, substitution answers with some fuel. -/
theorem machine_sound {D : Defs} {M : Mem n} (hM : Fair D True M) {G u} {t r : Tm n} :
    ∀ {Ms : List (Mem n)}, (∀ M' ∈ Ms, ∃ f, Fair D f M') → machine D M G u t Ms = some r → ∃ F, whnf D F u t = some r
  | [], _, h => once_sound hM h
  | M' :: Ms, hs, h => by
    unfold machine at h
    split at h
    · next e => cases h; obtain ⟨_, h'⟩ := hs M' (.head _); exact once_sound h' e
    · exact machine_sound hM (fun N hN => hs N (.tail _ hN)) h

/-- What substitution answers, the machine answers with the same fuel. `M` drops no source, so that
    everything can be read back. -/
theorem machine_complete {D : Defs} {M : Mem n} (hM : Fair D True M) (hr : ∀ H t, M.read H t = true) {F u}
    {t r : Tm n} (h : whnf D F u t = some r) :
    ∀ {Ms : List (Mem n)}, (∀ M' ∈ Ms, ∃ f, Fair D f M') → machine D M F u t Ms = some r
  | [], _ => once_complete hM hr h
  | M' :: Ms, hs => by
    unfold machine
    split
    · next e => obtain ⟨_, h'⟩ := hs M' (.head _); obtain ⟨G, hG⟩ := once_sound h' e; rw [whnf_det h hG]
    · exact machine_complete hM hr h fun N hN => hs N (.tail _ hN)

/-- With more fuel, the machine gives the same answer. -/
theorem machine_mono {D : Defs} {M : Mem n} (hM : Fair D True M) {G G' u} {t r : Tm n} (hle : G ≤ G') :
    ∀ {Ms : List (Mem n)}, (∀ M' ∈ Ms, ∃ f, Fair D f M') → machine D M G u t Ms = some r →
      machine D M G' u t Ms = some r
  | [], _, h => once_mono hle h
  | M' :: Ms, hs, h => by
    have h0 := h
    unfold machine at h ⊢
    split at h
    · next e => cases h; rw [once_mono hle e]
    · split
      · next e =>
        obtain ⟨_, h'⟩ := hs M' (.head _)
        obtain ⟨F, hF⟩ := machine_sound hM hs h0
        obtain ⟨F', hF'⟩ := once_sound h' e
        rw [whnf_det hF hF']
      · exact machine_mono hM hle (fun N hN => hs N (.tail _ hN)) h

#print axioms machine_sound
#print axioms machine_complete
#print axioms machine_mono
#print axioms fair_of_kept
