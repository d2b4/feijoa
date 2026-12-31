import Feijoa.Kernel.Eval.Spine
import Feijoa.Kernel.Eval.Shared.Table
import Feijoa.Syntax.Uses

/-!
# What the parts of the table stand for

For the proofs about the evaluator that keeps the values of arguments (ADR-36). `τ a` is the term that
the cell `a` stands for. It is not in the table: the proofs carry it along.

* `den`: the term that an argument, a closure, a value or a step stands for.
* `Refs`: the cells that it needs. Its meaning depends on `τ` only there (`den_congr`), and each of
  them stands for a smaller term (`size_lt`), except for a variable alone.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable {d n : Nat}

/-! ## Arguments and environments -/

def Arg.den (τ : Nat → Tm d n) : Arg d n → Tm d n
  | .atom t _ => t
  | .ref a => τ a

def Arg.Refs : Arg d n → Nat → Prop
  | .atom _ _, _ => False
  | .ref a, b => a = b

/-- The substitution `σ` with `t` for the variable 0. -/
def consSub {k : Nat} (t : Tm d n) (σ : TSub d n (n + k)) : TSub d n (n + (k + 1)) :=
  fun i => Fin.cases t σ i

/-- The substitution that an environment stands for. -/
def Env.sub (τ : Nat → Tm d n) : {k : Nat} → Env d n k → TSub d n (n + k)
  | _, .nil => TSub.id
  | _, .cons ρ x => consSub (x.den τ) (ρ.sub τ)

/-- The cells of the entries that have a bit in `need`. -/
def Env.Refs : {k : Nat} → Env d n k → Nat → Nat → Prop
  | _, .nil, _, _ => False
  | _, .cons ρ x, need, a => (need % 2 = 1 ∧ x.Refs a) ∨ ρ.Refs (need / 2) a

theorem consSub_eq {k : Nat} (t : Tm d n) (σ : TSub d n (n + k)) :
    consSub t σ = TSub.comp (TSub.single t) (TSub.lift σ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [consSub, Fin.cases_succ, TSub.comp, TSub.lift]
  exact ((σ j).tsubst1_tshift t).symm

theorem Env.sub_lt (τ : Nat → Tm d n) : ∀ {k : Nat} (ρ : Env d n k) (i : Nat) (h : i < k) (h' : i < n + k),
    ρ.sub τ ⟨i, h'⟩ = (ρ.get i h).den τ
  | _, .nil, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, .cons _ _, 0, _, _ => rfl
  | _, .cons ρ _, i + 1, h, h' => ρ.sub_lt τ i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

theorem Env.sub_ge (τ : Nat → Tm d n) : ∀ {k : Nat} (ρ : Env d n k) (i : Nat) (_ : ¬ i < k)
    (h' : i < n + k) (h'' : i - k < n), ρ.sub τ ⟨i, h'⟩ = .var ⟨i - k, h''⟩
  | _, .nil, _, _, _, _ => rfl
  | _, .cons _ _, 0, h, _, _ => absurd (Nat.succ_pos _) h
  | k + 1, .cons ρ _, i + 1, h, h', h'' => by
      have := ρ.sub_ge τ i (fun c => h (Nat.succ_lt_succ c)) (Nat.lt_of_succ_lt_succ h') (by omega)
      simp only [Nat.add_sub_add_right]
      exact this

theorem Env.refs_get {a : Nat} : ∀ {k : Nat} (ρ : Env d n k) (need i : Nat) (h : i < k),
    need.testBit i = true → (ρ.get i h).Refs a → ρ.Refs need a
  | _, .nil, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _, .cons _ _, need, 0, _, hb, hr => .inl ⟨by simpa only [Nat.testBit_zero, decide_eq_true_eq] using hb, hr⟩
  | _, .cons ρ _, need, i + 1, h, hb, hr =>
      .inr (ρ.refs_get (need / 2) i (Nat.lt_of_succ_lt_succ h) (by rwa [Nat.testBit_succ] at hb) hr)

theorem Env.get_refs {a : Nat} : ∀ {k : Nat} (ρ : Env d n k) (need : Nat), ρ.Refs need a →
    ∃ i, ∃ h : i < k, need.testBit i = true ∧ ρ.get i h = .ref a
  | _, .nil, _, h => h.elim
  | _, .cons ρ x, need, h => by
      rcases h with ⟨hb, hr⟩ | h
      · refine ⟨0, Nat.succ_pos _, by simpa only [Nat.testBit_zero, decide_eq_true_eq] using hb, ?_⟩
        cases x with
        | atom => exact hr.elim
        | ref b => exact congrArg Arg.ref hr
      · obtain ⟨i, hi, hb, hr⟩ := ρ.get_refs (need / 2) h
        exact ⟨i + 1, Nat.succ_lt_succ hi, by rwa [Nat.testBit_succ], hr⟩

theorem Arg.den_congr {τ τ' : Nat → Tm d n} : ∀ (x : Arg d n), (∀ a, x.Refs a → τ' a = τ a) →
    x.den τ' = x.den τ
  | .atom _ _, _ => rfl
  | .ref a, h => h a rfl

theorem Env.sub_congr {τ τ' : Nat → Tm d n} {k : Nat} (ρ : Env d n k) (need : Nat)
    (h : ∀ a, ρ.Refs need a → τ' a = τ a) : (ρ.sub τ').Agree (ρ.sub τ) 0 k need := by
  intro ⟨i, hi⟩ hb
  by_cases hk : i < k
  · rw [ρ.sub_lt τ' i hk, ρ.sub_lt τ i hk]
    exact Arg.den_congr _ fun a ha => h a (ρ.refs_get need i hk (hb (Nat.zero_le _) (by simpa only [Nat.zero_add] using hk)) ha)
  · rw [ρ.sub_ge τ' i hk hi (by omega), ρ.sub_ge τ i hk hi (by omega)]

/-! ## Closures, steps and values -/

def Clo.den (τ : Nat → Tm d n) (c : Clo d n) : Tm d n := c.t.tsubst (c.ρ.sub τ)
def Clo.Refs (c : Clo d n) (a : Nat) : Prop := c.ρ.Refs (c.t.used 0 c.k) a

def Code.den (τ : Nat → Tm d n) : Code d n → Tm d n
  | .clo c => c.den τ
  | .elim c p => setScrut (p.den τ) (c.den τ)
  | .app c xs => mkApps (c.den τ) (xs.map (·.den τ))
def Code.Refs : Code d n → Nat → Prop
  | .clo c, a => c.Refs a
  | .elim c p, a => c.Refs a ∨ p.Refs a
  | .app c xs, a => c.Refs a ∨ ∃ x ∈ xs, x.Refs a

def Val.den (τ : Nat → Tm d n) : Val d n → Tm d n
  | .clo c => c.den τ
  | .con1 op x => .unOp op (x.den τ)
  | .con2 op x y => .binOp op (x.den τ) (y.den τ)
  | .tm t => t
def Val.Refs : Val d n → Nat → Prop
  | .clo c, a => c.Refs a
  | .con1 _ x, a => x.Refs a
  | .con2 _ x y, a => x.Refs a ∨ y.Refs a
  | .tm _, _ => False

def Root.Refs : Root d n → Nat → Prop
  | .code s, a => s.Refs a
  | .args xs, a => ∃ x ∈ xs, x.Refs a
  | .upd b, a => b = a
/-- The cells that the waiting steps need. -/
def RootRefs (rs : List (Root d n)) (a : Nat) : Prop := ∃ r ∈ rs, r.Refs a

section
variable {τ τ' : Nat → Tm d n}

theorem Clo.den_congr (c : Clo d n) (h : ∀ a, c.Refs a → τ' a = τ a) : c.den τ' = c.den τ :=
  Tm.tsubst_congr_used c.t 0 c.k (c.ρ.sub_congr _ h)

theorem Code.den_congr : ∀ (s : Code d n), (∀ a, s.Refs a → τ' a = τ a) → s.den τ' = s.den τ
  | .clo c, h => c.den_congr h
  | .elim c p, h => by
      simp only [Code.den, c.den_congr fun a ha => h a (.inl ha), p.den_congr fun a ha => h a (.inr ha)]
  | .app c xs, h => by
      simp only [Code.den, c.den_congr fun a ha => h a (.inl ha)]
      congr 1
      exact List.map_congr_left fun x hx => x.den_congr fun a ha => h a (.inr ⟨x, hx, ha⟩)

theorem Val.den_congr : ∀ (v : Val d n), (∀ a, v.Refs a → τ' a = τ a) → v.den τ' = v.den τ
  | .clo c, h => c.den_congr h
  | .con1 _ x, h => by simp only [Val.den, x.den_congr h]
  | .con2 _ x y, h => by
      simp only [Val.den, x.den_congr fun a ha => h a (.inl ha), y.den_congr fun a ha => h a (.inr ha)]
  | .tm _, _ => rfl

end

/-! ## Well-formed steps and values -/

/-- Steps that a cell can hold. -/
def Code.Stored : Code d n → Prop
  | .clo c => c.t.isVar = false ∧ isLam c.t = false
  | .elim c _ => scrut? c.t = some .tt
  | .app _ _ => False

/-- Steps that can be evaluated. A variable of the environment is not one: it takes no fuel. -/
def Code.Ok : Code d n → Prop
  | .clo c => ∀ x, c.t = .var x → ¬ x.val < c.k
  | .elim c _ => scrut? c.t = some .tt
  | .app _ xs => xs ≠ []

def Val.Ok : Val d n → Prop
  | .clo c => isLam c.t = true ∨ ∃ b, c.t = .plam b
  | .tm t => isLam t = false
  | _ => True

theorem Code.Stored.ok : ∀ {s : Code d n}, s.Stored → s.Ok
  | .clo c, h => fun x hx => by have := h.1; rw [hx] at this; cases this
  | .elim _ _, h => h

theorem isLam_tsubst {m : Nat} {t : Tm d n} (h : t.isVar = false) (γ : TSub d m n) :
    isLam (t.tsubst γ) = isLam t := by
  cases t <;> first | rfl | cases h

theorem isApp_tsubst {m : Nat} {t : Tm d n} (h : t.isVar = false) (γ : TSub d m n) :
    isApp (t.tsubst γ) = isApp t := by
  cases t <;> first | cases h; done | (rename_i op _ _; cases op <;> rfl) | rfl

theorem scrut_isVar {t p : Tm d n} (h : scrut? t = some p) : t.isVar = false := by
  cases t <;> first | rfl | cases h

theorem scrut_tsubst {m : Nat} {t p : Tm d n} (h : scrut? t = some p) (γ : TSub d m n) :
    scrut? (t.tsubst γ) = some (p.tsubst γ) := by
  cases t <;> first | (cases h; rfl) | (rename_i op _; cases op <;> first | (cases h; rfl) | cases h) | cases h

theorem isLam_setScrut {t p : Tm d n} (h : scrut? t = some p) (q : Tm d n) :
    isLam (setScrut q t) = false ∧ isApp (setScrut q t) = false := by
  cases t <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | (rename_i op _; cases op <;> first | (cases h; exact ⟨rfl, rfl⟩) | cases h)
    | cases h

theorem Code.Stored.not_lam {τ : Nat → Tm d n} : ∀ {s : Code d n}, s.Stored → isLam (s.den τ) = false
  | .clo _, h => (isLam_tsubst h.1 _).trans h.2
  | .elim _ _, h => (isLam_setScrut (scrut_tsubst h _) _).1

/-- A value is a `λ` exactly if it is a closure of one. -/
theorem Val.Ok.isLam {τ : Nat → Tm d n} : ∀ {v : Val d n}, v.Ok → isLam (v.den τ) = true →
    ∃ c, v = .clo c ∧ isLam c.t = true
  | .clo c, h, hl => by
      rcases h with h | ⟨b, h⟩
      · exact ⟨c, rfl, h⟩
      · simp only [Val.den, Clo.den, h] at hl; cases hl
  | .con1 _ _, _, h => nomatch h
  | .con2 _ _ _, _, h => nomatch h
  | .tm t, h, hl => by simp only [Val.den] at hl; rw [show Kernel.isLam t = false from h] at hl; cases hl

/-! ## Sizes -/

theorem Clo.size_le {τ : Nat → Tm d n} {c : Clo d n} {a : Nat} (h : c.Refs a) :
    (τ a).size ≤ (c.den τ).size ∧ (c.t.isVar = false → (τ a).size < (c.den τ).size) := by
  obtain ⟨i, hi, hb, hg⟩ := c.ρ.get_refs _ h
  have := Tm.size_le_of_used (γ := c.ρ.sub τ) c.t 0 c.k ⟨i, by omega⟩ (Nat.zero_le _) hb
  rwa [c.ρ.sub_lt τ i hi, hg] at this

theorem size_setScrut {t : Tm d n} (h : scrut? t = some .tt) (p : Tm d n) :
    t.size ≤ (setScrut p t).size ∧ p.size < (setScrut p t).size := by
  have h1 : 1 ≤ p.size := Tm.one_le_size p
  cases t <;> first
    | (cases h; simp only [setScrut, Tm.size]; exact ⟨by omega, by omega⟩)
    | (rename_i op _; cases op <;> first | (cases h; simp only [setScrut, Tm.size]; exact ⟨by omega, by omega⟩) | cases h)
    | cases h

theorem Code.Stored.size_lt {τ : Nat → Tm d n} {a : Nat} : ∀ {s : Code d n}, s.Stored → s.Refs a →
    (τ a).size < (s.den τ).size
  | .clo _, h, hr => (Clo.size_le hr).2 h.1
  | .elim c p, h, hr => by
      have := size_setScrut (scrut_tsubst h (c.ρ.sub τ)) (p.den τ)
      rcases hr with hr | hr
      · exact Nat.lt_of_lt_of_le ((Clo.size_le hr).2 (scrut_isVar h)) this.1
      · cases p with
        | atom => exact hr.elim
        | ref b => cases hr; exact this.2

theorem Val.Ok.size_lt {τ : Nat → Tm d n} {a : Nat} : ∀ {v : Val d n}, v.Ok → v.Refs a →
    (τ a).size < (v.den τ).size
  | .clo c, h, hr => (Clo.size_le hr).2 (by
      rcases h with h | ⟨b, h⟩
      · cases e : c.t <;> first | rfl | (rw [e] at h; cases h)
      · rw [h]; rfl)
  | .con1 _ (.ref b), _, hr => by cases hr; simp only [Val.den, Arg.den, Tm.size]; omega
  | .con2 _ x y, _, hr => by
      simp only [Val.den, Tm.size]
      rcases hr with hr | hr
      · cases x with
        | atom => exact hr.elim
        | ref b => cases hr; simp only [Arg.den]; omega
      · cases y with
        | atom => exact hr.elim
        | ref b => cases hr; simp only [Arg.den]; omega

theorem size_le_mkApps : ∀ (t : Tm d n) (us : List (Tm d n)), t.size ≤ (mkApps t us).size ∧
    (us ≠ [] → t.size < (mkApps t us).size) ∧ ∀ u ∈ us, u.size < (mkApps t us).size
  | _, [] => ⟨Nat.le_refl _, fun h => absurd rfl h, nofun⟩
  | t, u :: us => by
      have ⟨h1, _, h3⟩ := size_le_mkApps (.app t u) us
      have : t.size < (Tm.app t u).size ∧ u.size < (Tm.app t u).size := by
        simp only [Tm.size]; exact ⟨by omega, by omega⟩
      refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le this.1 h1), fun _ => Nat.lt_of_lt_of_le this.1 h1, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Nat.lt_of_lt_of_le this.2 h1
      · exact h3 w hw

end Feijoa.Kernel.Shared
