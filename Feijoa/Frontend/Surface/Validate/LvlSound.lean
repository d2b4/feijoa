import Feijoa.Frontend.Resolve.Elab.Sound
import Feijoa.Frontend.Surface.Validate.Defs

/-!
# Correctness of the Validator's Level Comparison (`Validate/LvlSound.lean`)

`sLvlEqv` accepts two surface levels exactly when they are equal for every value of their level
parameters (`sLvlEqv_iff`), and elaborating such levels gives equal core levels
(`sLvlEqv_elabLvl`).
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

/-- `sLvlListEqv` accepts exactly the lists that are equal level by level. -/
theorem sLvlListEqv_iff : ∀ {as bs : List SLvl}, sLvlListEqv as bs = true ↔
    ∀ ρ : Name → Nat, as.map (sLvlEval ρ) = bs.map (sLvlEval ρ)
  | [], [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h (fun _ => 0))⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h (fun _ => 0))⟩
  | a :: as, b :: bs => by
      have hstep : sLvlListEqv (a :: as) (b :: bs) = true ↔
          sLvlEqv a b = true ∧ sLvlListEqv as bs = true := by
        simp only [sLvlListEqv]
        cases sLvlEqv a b <;> simp
      rw [hstep, sLvlEqv_iff, sLvlListEqv_iff]
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨fun ⟨h1, h2⟩ ρ => ⟨h1 ρ, h2 ρ⟩, fun h => ⟨fun ρ => (h ρ).1, fun ρ => (h ρ).2⟩⟩

/-- Elaboration preserves the value of a level. -/
private theorem eval_of_elabLvl {lctx : List Name} (σ : Nat → Nat) {sl : SLvl} {l : Lvl}
    (h : ElabLvl lctx sl l) :
    l.eval σ = sLvlEval (fun x => ((lookupLocal lctx x).map fun i => σ i.val).getD 0) sl := by
  induction h with
  | nat => exact Lvl.eval_ofNat σ _
  | var hx => simp only [Lvl.eval, sLvlEval, hx, Option.map_some, Option.getD_some]
  | succ _ ih => exact congrArg (· + 1) ih
  | lmax _ _ iha ihb => simp only [Lvl.eval, sLvlEval, iha, ihb]

/-- Levels that `sLvlEqv` accepts elaborate to equal core levels, under any level parameters. -/
theorem sLvlEqv_elabLvl {lctx : List Name} {a b : SLvl} {la lb : Lvl}
    (h : sLvlEqv a b = true) (ha : ElabLvl lctx a la) (hb : ElabLvl lctx b lb) :
    Lvl.Eqv la lb := fun σ => by
  rw [eval_of_elabLvl σ ha, eval_of_elabLvl σ hb, sLvlEqv_iff.mp h]

end Feijoa.Frontend.Surface
