import Feijoa.Cost.CountingCheck
import Feijoa.Extract.Counting.Print

/-!
# What it costs to print a generated counting function (ADR-33)

`showDefs_steps_le` says that the printer takes a number of steps in proportion to the size of the definitions,
the written types included. The printer puts each piece of text in front of a list, so the number of pieces has
the same bound, and joining them takes time in proportion to the number of characters. A line break has at most
61 characters, because `Piece.show` stops indenting there.
-/

namespace Feijoa.Extract

count_steps IRTy.show IRTy.showTop parens withType NatOp.libName StepLib.libName StepLib.show FjExpr.show FjExpr.showDef showDefs

theorem IRTy.show_steps_le (A : IRTy) : ∀ k, show.steps A k ≤ A.nodes := by
  induction A with
  | unit | bool | nat => intro k; exact Nat.le_refl _
  | pair A B iha ihb | sum A B iha ihb | arr A B iha ihb =>
      intro k; unfold_steps; simp only [nodes]; use_bounds [iha, ihb]; omega
  | list A ih => intro k; unfold_steps; simp only [nodes]; use_bounds [ih]; omega

theorem IRTy.showTop_steps_le (A : IRTy) (k : List Piece) : showTop.steps A k ≤ A.nodes + 1 := by
  cases A with
  | unit | bool | nat => exact Nat.le_refl _
  | _ => unfold_steps; simp only [nodes]; use_bounds [IRTy.show_steps_le]; omega

theorem StepLib.show_steps_le {A : IRTy} (l : StepLib A) (k : List Piece) : show.steps l k ≤ 2 * l.types + 3 := by
  cases l with
  | op o => cases o <;> exact Nat.le_refl _
  | divMod | powRun => exact Nat.le_succ _
  | tick A | resume A | stopTwice A | stopFold A =>
      unfold_steps; simp only [types]; use_bounds [IRTy.show_steps_le]; omega
  | bnd A B => unfold_steps; simp only [types]; use_bounds [IRTy.show_steps_le]; omega

theorem parens_steps_le {atom : Bool} {f : List Piece → List Piece} {f_steps : List Piece → Nat} {n : Nat}
    (h : ∀ k, f_steps k ≤ n) (k : List Piece) : parens.steps atom f f_steps k ≤ n + 1 := by
  unfold parens.steps; cases atom <;> exact Nat.succ_le_succ (h _)

theorem withType_steps_le' {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) {f : Bool → List Piece → List Piece}
    {f_steps : Bool → List Piece → Nat} {n : Nat} (h : ∀ b k, f_steps b k ≤ n) (k : List Piece) :
    withType.steps e.needsType A f f_steps k ≤ n + e.typed + 2 := by
  unfold withType.steps FjExpr.typed
  cases e.needsType
  · exact Nat.succ_le_succ (Nat.le_trans (h _ _) (Nat.le_succ _))
  · have h1 := A.showTop_steps_le (")" :: k); have h2 := h false (" : " :: A.showTop (")" :: k))
    show _ + _ + 1 ≤ _; dsimp only; omega

/-- `total` without the definitions that `e` names. -/
def FjExpr.own : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → Nat
  | _, _, .var m => m.idx + 1
  | _, _, .named _ _ => 1
  | _, _, .lib l => l.types + 1
  | _, _, .unitLit | _, _, .bLit _ | _, _, .nLit _ => 1
  | _, .list A, .nil => A.nodes + 2
  | _, _, .succ e => e.own + 1
  | _, _, .fst e | _, _, .snd e => e.own + e.typed + 1
  | _, .sum A B, .inl e => e.own + (A.nodes + B.nodes) + 2
  | _, .sum A B, .inr e => e.own + (A.nodes + B.nodes) + 2
  | _, .arr A _, .lam e => e.own + A.nodes + 1
  | _, _, .pair a b | _, _, .cons a b => a.own + b.own + 1
  | _, _, .app a b => a.own + a.typed + b.own + 1
  | _, C, .ite a b c | _, C, .natRec a b c | _, C, .sumRec a b c => a.own + b.own + c.own + C.nodes + 1
  | _, C, .listRec a b c => a.own + b.own + c.own + c.typed + C.nodes + 1

theorem FjExpr.typed_show_steps_le {Γ : List IRTy} {A : IRTy}
    (e : FjExpr Γ A) {N : Nat} (h : ∀ n i a k, show.steps n i a e k ≤ N) (n i : Nat) (k : List Piece) :
    withType.steps e.needsType A (fun a k => e.show n i a k) (fun a k => show.steps n i a e k) k ≤
      N + e.typed + 2 :=
  withType_steps_le' e (fun a k => h n i a k) k

theorem FjExpr.typed_show_steps_le' {Γ : List IRTy} {A : IRTy}
    (e : FjExpr Γ A) {N : Nat} (h : ∀ n i a k, show.steps n i a e k ≤ N) (n i : Nat) (k : List Piece) :
    withType.steps e.needsType A (fun _ k => e.show n i false k)
      (fun _ k => show.steps n i false e k) k ≤ N + e.typed + 2 :=
  withType_steps_le' e (fun _ k => h n i false k) k

theorem FjExpr.show_steps_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ (n indent : Nat) (atom : Bool) (k : List Piece),
      show.steps n indent atom e k ≤ 20 * e.own := by
  induction e with
  | var m => intro n i a k; have := m.idx_steps; unfold_steps; simp only [own]; omega
  | lib l =>
      intro n i a k; unfold_steps; simp only [own]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le l.show_steps_le k)) ?_; omega
  | named j e => intro n i a k; unfold_steps; simp only [own]; omega
  | unitLit | nLit => intro n i a k; unfold_steps; simp only [own]; omega
  | bLit b => intro n i a k; unfold_steps; simp only [own]; omega
  | nil => intro n i a k; unfold_steps; simp only [own]; use_bounds [IRTy.showTop_steps_le]; simp only [IRTy.nodes] at *; omega
  | succ e ih =>
      intro n i a k; unfold_steps; simp only [own]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (fun k => ih _ _ _ _) k)) ?_; omega
  | fst e ih | snd e ih =>
      intro n i a k; unfold_steps; simp only [own]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (n := 20 * e.own + e.typed + 3) (fun k => ?_) k)) (by omega)
      have typed := typed_show_steps_le e ih
      use_bounds [needsType_steps, typed]; omega
  | inl e ih | inr e ih =>
      intro n i a k; unfold_steps; simp only [own]
      use_bounds [ih, IRTy.showTop_steps_le]; simp only [IRTy.nodes] at *; omega
  | lam e ih =>
      intro n i a k; unfold_steps; simp only [own, ]
      use_bounds [ih, IRTy.showTop_steps_le]; omega
  | pair a b iha ihb => intro n i a k; unfold_steps; simp only [own]; use_bounds [iha, ihb]; omega
  | cons a b iha ihb =>
      intro n i atom k; unfold_steps; simp only [own]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (n := 20 * (a.own + b.own)) (fun k => ?_) k)) (by omega)
      use_bounds [iha, ihb]; omega
  | app a b iha ihb =>
      intro n i atom k; unfold_steps; simp only [own]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (n := 20 * (a.own + b.own) + a.typed + 3) (fun k => ?_) k)) (by omega)
      have typed := typed_show_steps_le' a iha
      use_bounds [needsType_steps, typed, ihb]; omega
  | @ite _ A a b c iha ihb ihc =>
      intro n i atom k; unfold_steps; simp only [own]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (n := 20 * (a.own + b.own + c.own) + A.nodes + 10) (fun k => ?_) k)) (by omega)
      use_bounds [iha, ihb, ihc, IRTy.showTop_steps_le]; omega
  | @natRec _ A a b c iha ihb ihc | @sumRec _ _ _ A a b c iha ihb ihc =>
      intro n i atom k; unfold_steps; simp only [own, ]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (n := 20 * (a.own + b.own + c.own) + A.nodes + 15) (fun k => ?_) k)) (by omega)
      use_bounds [iha, ihb, ihc, IRTy.showTop_steps_le]; omega
  | @listRec _ _ A a b c iha ihb ihc =>
      intro n i atom k; unfold_steps; simp only [own, ]
      refine Nat.le_trans (Nat.succ_le_succ (parens_steps_le (n := 20 * (a.own + b.own + c.own) + c.typed + A.nodes + 15) (fun k => ?_) k)) (by omega)
      have typed := typed_show_steps_le c ihc
      use_bounds [iha, ihb, needsType_steps, typed, IRTy.showTop_steps_le]; omega

theorem FjExpr.showDef_steps_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) :
    ∀ n k, showDef.steps n e k ≤ 20 * e.own + A.nodes + 5 := by
  have body : ∀ {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) (n : Nat) (k : List Piece),
      show.steps n 2 false e k +
        IRTy.showTop.steps A (" :=" :: .newLine 2 :: e.show n 2 false k) + 1 ≤ 20 * e.own + A.nodes + 5 := by
    intro Γ A e n k
    have := e.show_steps_le; use_bounds [this, IRTy.showTop_steps_le]; omega
  induction e with
  | lam e ih =>
      intro n k; unfold_steps; simp only [own, IRTy.nodes]
      use_bounds [ih, IRTy.showTop_steps_le]; omega
  | _ => intro n k; exact body _ n k

/-- The size of the definitions in a list, without the definitions that these name. -/
def defSizes : List StepNeed → Nat
  | [] => 0
  | .lib _ :: rest => defSizes rest
  | .named (A := A) _ e :: rest => e.own + A.nodes + defSizes rest

theorem FjExpr.defSizes_needs {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ rest,
    e.own + defSizes (e.needs rest) ≤ e.total + defSizes rest := by
  induction e with
  | var | lib | unitLit | bLit | nLit | nil => intro rest; simp only [needs, total, own, defSizes]; omega
  | named i e ih => intro rest; have := ih (.named i e :: rest); simp only [needs, total, own, defSizes] at *; omega
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih | lam e ih =>
      intro rest; have := ih rest; simp only [needs, total, own]; omega
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro rest; have := iha (b.needs rest); have := ihb rest; simp only [needs, total, own]; omega
  | ite a b c iha ihb ihc | natRec a b c iha ihb ihc | sumRec a b c iha ihb ihc | listRec a b c iha ihb ihc =>
      intro rest; have := iha (b.needs (c.needs rest)); have := ihb (c.needs rest); have := ihc rest
      simp only [needs, total, own]; omega

theorem showDefs_steps_le :
    ∀ needs, showDefs.steps needs ≤ 20 * defSizes needs + 7 * needs.length + 1
  | [] => Nat.le_refl _
  | .lib _ :: needs => by have := showDefs_steps_le  needs; unfold_steps; simp only [defSizes, List.length]; omega
  | .named i e :: needs => by
      have := showDefs_steps_le  needs
      have := e.showDef_steps_le 0 ("\n" :: showDefs needs)
      unfold_steps; simp only [defSizes, List.length]; omega

/-- **Printing the module that counts `p`**, with `M` as in `stepTerm_steps_le`: making the definitions, finding
    them and writing their text. -/
theorem ExtractedProg.showSteps_steps_le (p : ExtractedProg) {M : Nat} (hM : 25 * (p.ir.nodes + p.ir.widest + 2) ≤ M)
    :
    let e := FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1
    stepTerm.steps p + FjExpr.needs.steps e [] + showDefs.steps (e.needs []) ≤ 4000 * (M * (M * M)) := by
  intro e
  have ⟨h1, h2⟩ := p.stepTerm_steps_le hM
  have h2 : e.total ≤ 110 * (M * (M * M)) := h2
  have h3 := e.needs_steps_le []
  have h4 : e.own + defSizes (e.needs []) ≤ e.total := e.defSizes_needs []
  have h5 : libSizes (e.needs []) + (e.needs []).length ≤ 2 * e.total := e.needs_sizes []
  have h6 := showDefs_steps_le (e.needs [])
  have h7 : 1 ≤ e.total := Nat.succ_le_succ (Nat.zero_le _)
  omega

end Feijoa.Extract
