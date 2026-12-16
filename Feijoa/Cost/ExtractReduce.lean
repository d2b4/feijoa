import Feijoa.Cost.Subst
import Feijoa.Extract.Reduce.Defs

/-!
# Step counts proved on the extraction reducer's sources (`Feijoa.Cost.ExtractReduce`, issue #124)

`extCofSatIdBool`, the extraction reducer's cofibration evaluator under the identity assignment, is
the `Id` run of its `MonadTick` source `extCofSatIdBoolM`. Run in `Cost`, the same source counts
its ticks:
- `extCofSatIdBoolM_cost_le`: it takes at most one step per `Cof` node (fewer when `∨` or `∧`
  short-circuits);
- `extCofSatIdBoolM_val`: the counted run returns production's verdict.

The only call the count leaves out is the flat `Dim.beq`, which compares two dimensions in
constant time.

`extWhnfTm` and `extNormTy` themselves are not yet counted sources (issue #124, row 2).

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

theorem extCofSatIdBoolM_cost_le {d : Nat} :
    (φ : Cof d) → (extCofSatIdBoolM (m := Cost) φ).cost ≤ φ.size
  | .ceq _ _ => by simp [extCofSatIdBoolM, Cof.size]
  | .cor a b => by
      have ha := extCofSatIdBoolM_cost_le a
      have hb := extCofSatIdBoolM_cost_le b
      simp only [extCofSatIdBoolM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .cand a b => by
      have ha := extCofSatIdBoolM_cost_le a
      have hb := extCofSatIdBoolM_cost_le b
      simp only [extCofSatIdBoolM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | .call a => by
      have ha := extCofSatIdBoolM_cost_le a
      simp only [extCofSatIdBoolM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      omega

theorem extCofSatIdBoolM_val {d : Nat} :
    (φ : Cof d) → (extCofSatIdBoolM (m := Cost) φ).val = extCofSatIdBool φ
  | .ceq _ _ => rfl
  | .cor a b => by
      have ha := extCofSatIdBoolM_val a
      have hb := extCofSatIdBoolM_val b
      rw [extCofSatIdBool_cor]
      simp only [extCofSatIdBoolM, Cost.bind_val]
      rw [ha]; cases extCofSatIdBool a <;> simp [hb]
  | .cand a b => by
      have ha := extCofSatIdBoolM_val a
      have hb := extCofSatIdBoolM_val b
      rw [extCofSatIdBool_cand]
      simp only [extCofSatIdBoolM, Cost.bind_val]
      rw [ha]; cases extCofSatIdBool a <;> simp [hb]
  | .call a => by
      have ha := extCofSatIdBoolM_val a
      rw [extCofSatIdBool_call]
      simp only [extCofSatIdBoolM, Cost.bind_val]
      exact ha

end Feijoa.Extract
