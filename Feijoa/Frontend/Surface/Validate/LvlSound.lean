import Feijoa.Frontend.Resolve.Elab.Sound
import Feijoa.Frontend.Surface.Validate.Numbered

/-!
# Correctness of the Validator's Level Comparison (`Validate/LvlSound.lean`)

`sLvlEqv` accepts two surface levels exactly when they are equal for every value of their level
parameters (`sLvlEqv_iff`), so a level of core that `Numbered.lvlOk` accepts has the value of the author's
level (`Numbered.lvlOk_elabLvl`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Frontend

/-- The value of a surface level when its parameters have the values `ρ`. -/
def sLvlEval (ρ : Name → Nat) : SLvl → Nat
  | .nat n => n
  | .var x => ρ x
  | .succ l => sLvlEval ρ l + 1
  | .lmax a b => max (sLvlEval ρ a) (sLvlEval ρ b)

private theorem getD_lvlNameIdx {x : Name} : ∀ {ns : List Name}, x ∈ ns →
    ns.getD (lvlNameIdx x ns) [] = x
  | y :: ys, h => by
      simp only [lvlNameIdx]
      cases hxy : nameEq x y with
      | true => exact (nameEq_true_iff.mp hxy).symm
      | false =>
          cases h with
          | head => rw [nameEq_true_iff.mpr rfl] at hxy; cases hxy
          | tail _ ht => simpa using getD_lvlNameIdx ht

/-- Reading each parameter through its number gives back the surface value. -/
private theorem eval_sLvlToLvl (σ : Nat → Nat) (ns : List Name) : ∀ l : SLvl,
    (sLvlToLvl ns l).eval σ = sLvlEval (fun x => σ (lvlNameIdx x ns)) l
  | .nat n => Lvl.eval_ofNat σ n
  | .var _ => rfl
  | .succ l => congrArg (· + 1) (eval_sLvlToLvl σ ns l)
  | .lmax a b => by
      simp only [sLvlToLvl, Lvl.eval, sLvlEval, eval_sLvlToLvl σ ns a, eval_sLvlToLvl σ ns b]

private theorem sLvlEval_congr {ρ₁ ρ₂ : Name → Nat} : ∀ {l : SLvl},
    (∀ x ∈ sLvlNames l, ρ₁ x = ρ₂ x) → sLvlEval ρ₁ l = sLvlEval ρ₂ l
  | .nat _, _ => rfl
  | .var x, h => h x (List.mem_singleton.mpr rfl)
  | .succ l, h => congrArg (· + 1) (sLvlEval_congr (l := l) h)
  | .lmax a b, h => by
      simp only [sLvlEval,
        sLvlEval_congr (l := a) (fun x hx => h x (List.mem_append_left _ hx)),
        sLvlEval_congr (l := b) (fun x hx => h x (List.mem_append_right _ hx))]

/-- `sLvlEqv` accepts exactly the levels that are equal for every value of their parameters. -/
theorem sLvlEqv_iff {a b : SLvl} :
    sLvlEqv a b = true ↔ ∀ ρ : Name → Nat, sLvlEval ρ a = sLvlEval ρ b := by
  unfold sLvlEqv
  cases hEq : sLvlEq a b with
  | true => exact ⟨fun _ _ => by rw [sLvlEq_true_iff.mp hEq], fun _ => rfl⟩
  | false =>
      dsimp only
      rw [Lvl.eqDec_iff]
      constructor
      · intro h ρ
        let ns := sLvlNames a ++ sLvlNames b
        have hσ := h (fun i => ρ (ns.getD i []))
        rw [eval_sLvlToLvl, eval_sLvlToLvl] at hσ
        have hback : ∀ x ∈ ns, ρ (ns.getD (lvlNameIdx x ns) []) = ρ x :=
          fun x hx => congrArg ρ (getD_lvlNameIdx hx)
        rw [sLvlEval_congr (l := a) (fun x hx => hback x (List.mem_append_left _ hx)),
          sLvlEval_congr (l := b) (fun x hx => hback x (List.mem_append_right _ hx))] at hσ
        exact hσ
      · intro h σ
        rw [eval_sLvlToLvl, eval_sLvlToLvl]
        exact h _

theorem ELvl.eval_toText (ρ : Name → Nat) : ∀ l : ELvl, sLvlEval ρ l.toText = match l with
    | .zero => 0
    | .succ l => sLvlEval ρ l.toText + 1
    | .lmax a b => max (sLvlEval ρ a.toText) (sLvlEval ρ b.toText)
    | .lparam x => ρ x
    | .lmeta _ => ρ ['?']
  | .zero | .lmax .. | .lparam _ | .lmeta _ => rfl
  | .succ l => by
      simp only [ELvl.toText]
      split
      · rename_i h; simp only [h, sLvlEval]
      · rfl

/-- The value of the author's level is the value of the kernel's level that the resolver makes from a
    level of core that `lvlOk` accepts beside it. `σ` gives the level parameters their values by number. -/
theorem Numbered.lvlOk_elabLvl {lctx : List Name} {a : SLvl} {b : ELvl} {l : Lvl}
    (h : Numbered.lvlOk a b = true) (hb : ElabLvl lctx b l) (σ : Nat → Nat) :
    l.eval σ = sLvlEval (fun x => ((lookupLocal lctx x).map fun i => σ i.val).getD 0) a := by
  rw [sLvlEqv_iff.mp h]; clear h
  induction hb with
  | zero => rfl
  | var hx => simp only [Lvl.eval, ELvl.toText, sLvlEval, hx, Option.map_some, Option.getD_some]
  | succ _ ih => rw [ELvl.eval_toText]; exact congrArg (· + 1) ih
  | lmax _ _ iha ihb => simp only [Lvl.eval, ELvl.toText, sLvlEval, iha, ihb]

end Feijoa.Frontend.Surface
