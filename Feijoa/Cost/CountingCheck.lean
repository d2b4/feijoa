import Feijoa.Cost.CountingFun
import Feijoa.Extract.Counting.CheckDefs

/-!
# What the check of a counting function costs before it asks the kernel (ADR-33)

`ExtractedProg.checkSteps` makes the definitions that a counting function has to consist of, writes their core
terms, and compares them with those of the checked module. `ExtractedProg.checkSteps_work` bounds the steps up to
the comparisons. A comparison with a declaration takes one step for each node that both have, so all of them
together are in proportion to the size of the definitions. That is not proved, because Lean derived the function
that compares terms. The kernel compares each function of `lib/` with the one that Feijoa knows. These have a fixed
size, apart from the types that they are used at.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

count_steps FjExpr.needs IRTy.toTy IRTy.toCode FjExpr.needsType Feijoa.Syntax.Tm.withType StepNames.op
  StepNames.named StepLib.quote FjExpr.core FjExpr.decl StepLib.closure
  NatOp.ctorIdx instDecidableEqNatOp IRTy.same StepLib.same isSeen addLibs libsOf

/-! ## The core terms -/

theorem IRTy.toTy_steps_le (A : IRTy) : ∀ {d n : Nat}, toTy.steps (d := d) (n := n) A ≤ A.nodes := by
  induction A with
  | unit | bool | nat => intro d n; exact Nat.le_refl _
  | pair A B iha ihb | sum A B iha ihb | arr A B iha ihb =>
      intro d n; unfold_steps; simp only [nodes]; use_bounds [iha, ihb]; omega
  | list A ih => intro d n; unfold_steps; simp only [nodes]; use_bounds [ih]; omega

theorem IRTy.toCode_steps_le (A : IRTy) : ∀ {d n : Nat}, toCode.steps (d := d) (n := n) A ≤ A.nodes := by
  induction A with
  | unit | bool | nat => intro d n; exact Nat.le_refl _
  | pair A B iha ihb | sum A B iha ihb | arr A B iha ihb =>
      intro d n; unfold_steps; simp only [nodes]; use_bounds [iha, ihb]; omega
  | list A ih => intro d n; unfold_steps; simp only [nodes]; use_bounds [ih]; omega

theorem StepLib.quote_steps_le (N : StepNames) {d n : Nat} {A : IRTy} (l : StepLib A) :
    quote.steps N (d := d) (n := n) l ≤ l.types + 2 := by
  cases l with
  | op o => cases o <;> exact Nat.le_refl _
  | divMod | powRun => exact Nat.le_succ _
  | _ => unfold_steps; simp only [types]; use_bounds [IRTy.toCode_steps_le]; omega

theorem withType_steps_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) {d n : Nat} (t : Tm d n) :
    Tm.withType.steps e.needsType A t ≤ e.typed + 1 := by
  have := A.toTy_steps_le (d := d) (n := n)
  unfold Tm.withType.steps FjExpr.typed
  cases e.needsType
  · exact Nat.le_refl _
  · exact Nat.succ_le_succ this

theorem FjExpr.needsType_steps {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : needsType.steps e ≤ 1 := by
  cases e <;> exact Nat.le_refl _

/-- The steps of the core terms of the definitions in a list. -/
def coreSteps (N : StepNames) : List StepNeed → Nat
  | [] => 0
  | .lib _ :: rest => coreSteps N rest
  | .named _ e :: rest => FjExpr.decl.steps N e + coreSteps N rest

/-- The core terms of all definitions of a module together take a number of steps in proportion to their size. -/
theorem FjExpr.core_steps_le (N : StepNames) {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) :
    ∀ (n : Nat) (h : Γ.length = n) (rest : List StepNeed),
      core.steps N e n h + coreSteps N (e.needs rest) ≤ 5 * e.total + coreSteps N rest := by
  induction e with
  | var m => intro n h rest; have := m.idx_steps; unfold_steps; simp only [needs, total]; omega
  | lib l => intro n h rest; unfold_steps; simp only [needs, total, coreSteps]; use_bounds [StepLib.quote_steps_le]; omega
  | @named _ A i e ih =>
      intro n h rest
      have := ih 0 rfl (.named i e :: rest); have := A.toTy_steps_le (d := 0) (n := 0)
      unfold_steps; simp only [needs, total, coreSteps, decl.steps, StepNames.named.steps] at *
      omega
  | unitLit | nLit => intro n h rest; unfold_steps; simp only [needs, total]; omega
  | bLit b => intro n h rest; cases b <;> (unfold_steps; simp only [needs, total]; omega)
  | nil => intro n h rest; unfold_steps; simp only [needs, total]; use_bounds [IRTy.toTy_steps_le]; simp only [IRTy.nodes] at *; omega
  | succ e ih => intro n h rest; have := ih n h rest; unfold_steps; simp only [needs, total]; omega
  | lam e ih =>
      intro n h rest; have := ih (n + 1) (congrArg (· + 1) h) rest; unfold_steps; simp only [needs, total]
      use_bounds [IRTy.toTy_steps_le]; omega
  | fst e ih | snd e ih =>
      intro n h rest; have := ih n h rest; unfold_steps; simp only [needs, total]
      use_bounds [withType_steps_le, needsType_steps]; omega
  | inl e ih | inr e ih =>
      intro n h rest; have := ih n h rest; unfold_steps; simp only [needs, total]
      use_bounds [IRTy.toTy_steps_le]; simp only [IRTy.nodes] at *; omega
  | pair a b iha ihb | cons a b iha ihb =>
      intro n h rest; have := iha n h (b.needs rest); have := ihb n h rest; unfold_steps; simp only [needs, total]; omega
  | app a b iha ihb =>
      intro n h rest; have := iha n h (b.needs rest); have := ihb n h rest; unfold_steps; simp only [needs, total]
      use_bounds [withType_steps_le, needsType_steps]; omega
  | ite a b c iha ihb ihc =>
      intro n h rest; have := iha n h (b.needs (c.needs rest)); have := ihb n h (c.needs rest); have := ihc n h rest
      unfold_steps; simp only [needs, total]; use_bounds [IRTy.toTy_steps_le]; omega
  | natRec a b c iha ihb ihc =>
      intro n h rest; have := iha n h (b.needs (c.needs rest))
      have := ihb (n + 2) (congrArg (· + 2) h) (c.needs rest); have := ihc n h rest
      unfold_steps; simp only [needs, total]; use_bounds [IRTy.toTy_steps_le]; omega
  | sumRec a b c iha ihb ihc =>
      intro n h rest; have := iha (n + 1) (congrArg (· + 1) h) (b.needs (c.needs rest))
      have := ihb (n + 1) (congrArg (· + 1) h) (c.needs rest); have := ihc n h rest
      unfold_steps; simp only [needs, total]; use_bounds [IRTy.toTy_steps_le]; omega
  | listRec a b c iha ihb ihc =>
      intro n h rest; have := iha n h (b.needs (c.needs rest))
      have := ihb (n + 3) (congrArg (· + 3) h) (c.needs rest); have := ihc n h rest
      unfold_steps; simp only [needs, total]
      use_bounds [IRTy.toTy_steps_le, withType_steps_le, needsType_steps]; omega

/-- Finding the definitions takes one step for each node. -/
theorem FjExpr.needs_steps_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ rest, needs.steps e rest ≤ e.total := by
  induction e with
  | var | lib | unitLit | bLit | nLit | nil => intro rest; unfold_steps; simp only [total]; omega
  | named i e ih | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      intro rest; unfold_steps; simp only [total]; use_bounds [ih]; omega
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro rest; unfold_steps; simp only [total]; use_bounds [iha, ihb]; omega
  | ite a b c iha ihb ihc | natRec a b c iha ihb ihc | sumRec a b c iha ihb ihc | listRec a b c iha ihb ihc =>
      intro rest; unfold_steps; simp only [total]; use_bounds [iha, ihb, ihc]; omega

/-! ## The functions of `lib/`

Each function of `lib/` is checked once. Finding the different ones among the calls is the removal of duplicates,
here with a list of those seen so far: each call compares its types with those of every one. -/

theorem IRTy.same_steps_le : ∀ A B : IRTy, same.steps A B ≤ A.nodes := by
  intro A
  induction A with
  | unit | bool | nat => intro B; cases B <;> exact Nat.le_refl _
  | pair A B iha ihb | sum A B iha ihb | arr A B iha ihb =>
      intro C
      cases C <;> first | (unfold_steps; simp only [nodes]; omega) | skip
      unfold_steps; simp only [nodes]
      exact Nat.succ_le_succ (Nat.add_le_add (iha _) (cond_le (ihb _) (Nat.zero_le _)))
  | list A ih =>
      intro C
      cases C <;> first | (unfold_steps; simp only [nodes]; omega) | skip
      unfold_steps; simp only [nodes]; use_bounds [ih]; omega

theorem StepLib.same_steps_le {A B : IRTy} (l : StepLib A) (l' : StepLib B) : same.steps l l' ≤ l.types + 4 := by
  cases l <;> cases l' <;> first | exact Nat.succ_le_succ (Nat.zero_le _) | skip
  case op.op o o' => cases o <;> cases o' <;> decide
  case bnd.bnd A B A' B' =>
    exact Nat.succ_le_succ (Nat.le_trans (Nat.add_le_add (A.same_steps_le A')
      (cond_le (B.same_steps_le B') (Nat.zero_le _))) (Nat.le_add_right _ 3))
  all_goals exact Nat.succ_le_succ (Nat.le_trans (IRTy.same_steps_le _ _) (Nat.le_add_right _ 3))

/-- The size of the types of a function, with a constant. -/
def AnyLib.weight (x : AnyLib) : Nat := x.2.types + 6

theorem isSeen_steps_le (x : AnyLib) : ∀ seen, isSeen.steps x seen ≤ x.weight * seen.length + 1
  | [] => Nat.le_refl _
  | y :: seen => by
      have ih := isSeen_steps_le x seen
      have := x.2.same_steps_le y.2
      unfold_steps
      rw [List.length_cons, Nat.mul_succ]
      have := cond_le (b := x.2.same y.2) (Nat.zero_le _) ih
      unfold AnyLib.weight at *
      omega

theorem length_addLibs : ∀ new seen, seen.length ≤ (addLibs new seen).length
  | [], _ => Nat.le_refl _
  | x :: new, seen => by
      refine Nat.le_trans ?_ (length_addLibs new _)
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ _

theorem length_libsOf : ∀ needs seen, seen.length ≤ (libsOf needs seen).length
  | [], _ => Nat.le_refl _
  | .named _ _ :: needs, seen => length_libsOf needs seen
  | .lib l :: needs, seen => Nat.le_trans (length_addLibs l.closure seen) (length_libsOf needs _)

def weights : List AnyLib → Nat
  | [] => 0
  | x :: xs => x.weight + weights xs

theorem addLibs_steps_le (L : Nat) : ∀ new seen, (addLibs new seen).length ≤ L →
    addLibs.steps new seen ≤ weights new * (L + 1) + 1
  | [], _, _ => by unfold_steps; omega
  | x :: new, seen, h => by
      have ih := addLibs_steps_le L new _ h
      have h1 := isSeen_steps_le x seen
      have h2 : x.weight * seen.length ≤ x.weight * L := Nat.mul_le_mul_left _ (Nat.le_trans (length_addLibs (x :: new) seen) h)
      unfold_steps
      rw [weights, Nat.add_mul, Nat.mul_succ x.weight]
      have : 6 ≤ x.weight := Nat.le_add_left _ _
      omega

theorem StepLib.closure_weights {A : IRTy} (l : StepLib A) : weights l.closure ≤ 60 * (l.types + 1) := by
  cases l with
  | op o => cases o <;> decide
  | divMod | powRun => decide
  | _ => simp only [closure, weights, AnyLib.weight, types, IRTy.nodes]; omega

/-- The sizes of the types of the functions in a list, each time that one is called. -/
def libSizes : List StepNeed → Nat
  | [] => 0
  | .lib l :: rest => l.types + 1 + libSizes rest
  | .named _ _ :: rest => libSizes rest

theorem libsOf_steps_le (L : Nat) : ∀ needs seen, (libsOf needs seen).length ≤ L →
    libsOf.steps needs seen ≤ 63 * (libSizes needs * (L + 1)) + needs.length + 1
  | [], _, _ => by unfold_steps; omega
  | .named _ _ :: needs, seen, h => by
      have := libsOf_steps_le L needs seen h
      unfold_steps; rw [libSizes, List.length_cons]; omega
  | .lib l :: needs, seen, h => by
      have ih := libsOf_steps_le L needs _ h
      have h1 := addLibs_steps_le L l.closure seen (Nat.le_trans (length_libsOf needs _) h)
      have h2 := Nat.mul_le_mul_right (L + 1) l.closure_weights
      have h3 : l.types + 1 ≤ (l.types + 1) * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h4 : StepLib.closure.steps l ≤ 1 := by cases l with | op o => cases o <;> exact Nat.le_refl _ | _ => exact Nat.le_refl _
      rw [Nat.mul_assoc] at h2
      unfold_steps
      rw [libSizes, List.length_cons, Nat.add_mul (l.types + 1)]
      omega

theorem FjExpr.needs_sizes {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ rest,
    libSizes (e.needs rest) + (e.needs rest).length ≤ 2 * e.total + libSizes rest + rest.length := by
  induction e with
  | var | unitLit | bLit | nLit | nil => intro rest; simp only [needs, total]; omega
  | lib l => intro rest; simp only [needs, total, libSizes, List.length_cons]; omega
  | named i e ih => intro rest; have := ih (.named i e :: rest); simp only [needs, total, libSizes, List.length_cons] at *; omega
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      intro rest; have := ih rest; simp only [needs, total]; omega
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro rest; have := iha (b.needs rest); have := ihb rest; simp only [needs, total]; omega
  | ite a b c iha ihb ihc | natRec a b c iha ihb ihc | sumRec a b c iha ihb ihc | listRec a b c iha ihb ihc =>
      intro rest; have := iha (b.needs (c.needs rest)); have := ihb (c.needs rest); have := ihc rest
      simp only [needs, total]; omega

/-- **The work of `ExtractedProg.checkSteps` before it asks the kernel**: finding the definitions, writing their core
    terms, and collecting the functions of `lib/` that they call, with `M` as in `stepTerm_steps_le`. All of it is
    in proportion to the size of the definitions, but for the last part: it compares each call with the different
    functions of `lib/` found so far. A function at two types counts as two. -/
theorem ExtractedProg.checkSteps_work (p : ExtractedProg) {M : Nat} (hM : 25 * (p.ir.nodes + p.ir.widest + 2) ≤ M) :
    let e := FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1
    ∀ N, stepTerm.steps p + FjExpr.needs.steps e [] + coreSteps N (e.needs []) + libsOf.steps (e.needs []) [] ≤
      16000 * (M * (M * M)) * ((libsOf (e.needs []) []).length + 1) := by
  intro e N
  have ⟨h1, h2⟩ := p.stepTerm_steps_le hM
  have h2 : e.total ≤ 110 * (M * (M * M)) := h2
  have h3 := e.needs_steps_le []
  have h4 : coreSteps N (e.needs []) ≤ 5 * e.total := Nat.le_trans (Nat.le_add_left _ _) (e.core_steps_le N 0 rfl [])
  have h5 : libSizes (e.needs []) + (e.needs []).length ≤ 2 * e.total := e.needs_sizes []
  generalize e.needs [] = needs at *
  have h6 := libsOf_steps_le _ needs [] (Nat.le_refl _)
  generalize (libsOf needs []).length = L at *
  have h7 : 1 ≤ e.total := Nat.succ_le_succ (Nat.zero_le _)
  have h8 : libSizes needs * (L + 1) ≤ 220 * (M * (M * M)) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have h9 : 220 * (M * (M * M)) ≤ 220 * (M * (M * M)) * (L + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.mul_assoc] at h8 h9 ⊢
  omega

end Feijoa.Extract
