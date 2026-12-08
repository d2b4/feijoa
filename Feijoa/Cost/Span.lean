import Feijoa.Cost.Tick
import Feijoa.Frontend.Span

/-!
# Step counts proved on `Span.nameEq` and `Span.modNameEq` (`Feijoa.Cost.Span`, issue #124)

`Feijoa.Frontend.nameEq` and `Feijoa.Frontend.modNameEq` run `nameEqM` and `modNameEqM` in `Id`.
Run in `Cost`, the same sources count every list step inspected:
- `nameEqM_cost`: comparing `a` and `b` spends at most `min a.length b.length + 1` steps
  (short-circuiting on the first mismatching character or list end) and exactly `a.length + 1`
  steps on equal names `a = b`;
- `modNameEqM_cost`: comparing module paths `a` and `b` spends at most
  `min (a.foldr (fun n acc => n.length + 2 + acc) 1) (b.foldr (fun n acc => n.length + 2 + acc) 1)`
  steps and exactly `a.foldr (fun n acc => n.length + 2 + acc) 1` steps on equal paths `a = b`;
- `nameEqM_val`, `modNameEqM_val`: each counted run returns production's `Bool` result.

This module belongs to the `FeijoaCost` library (`Feijoa/Audit.lean` imports it; `feijoa` does not).
-/

namespace Feijoa.Frontend

private theorem ite_true_of_dec {α : Type} {P : Prop} [h : Decidable P] (hp : P) (x y : α) :
    @ite α P h x y = x := by
  cases h with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hp)

private theorem ite_false_of_dec {α : Type} {P : Prop} [h : Decidable P] (hnp : ¬ P) (x y : α) :
    @ite α P h x y = y := by
  cases h with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

theorem nameEqM_val : ∀ (a b : Name), (nameEqM (m := Cost) a b).val = nameEq a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c1 :: s1, c2 :: s2 => by
      change (if c1 = c2 then nameEqM (m := Cost) s1 s2 else pure false).val =
        if c1 = c2 then nameEq s1 s2 else false
      cases decEq c1 c2 with
      | isTrue hc =>
          rw [ite_true_of_dec hc, ite_true_of_dec hc]
          exact nameEqM_val s1 s2
      | isFalse hc =>
          rw [ite_false_of_dec hc, ite_false_of_dec hc]
          rfl

private theorem nameEqM_cost_le : ∀ (a b : Name),
    (nameEqM (m := Cost) a b).cost ≤ min a.length b.length + 1
  | [], [] => by decide
  | [], _ :: _ => by show 1 ≤ min 0 _ + 1; omega
  | _ :: _, [] => by show 1 ≤ min _ 0 + 1; omega
  | c1 :: s1, c2 :: s2 => by
      have hunf : (nameEqM (m := Cost) (c1 :: s1) (c2 :: s2)).cost =
          1 + (if c1 = c2 then nameEqM (m := Cost) s1 s2 else pure false).cost := rfl
      rw [hunf, List.length_cons, List.length_cons]
      cases decEq c1 c2 with
      | isTrue hc =>
          rw [ite_true_of_dec hc]
          have ih := nameEqM_cost_le s1 s2
          omega
      | isFalse hc =>
          rw [ite_false_of_dec hc]
          show 1 + 0 ≤ _
          omega

private theorem nameEqM_cost_self : ∀ (a : Name),
    (nameEqM (m := Cost) a a).cost = a.length + 1
  | [] => rfl
  | c :: s => by
      have hunf : (nameEqM (m := Cost) (c :: s) (c :: s)).cost =
          1 + (if c = c then nameEqM (m := Cost) s s else pure false).cost := rfl
      rw [hunf, ite_true_of_dec rfl, nameEqM_cost_self s, List.length_cons]
      omega

theorem nameEqM_cost (a b : Name) :
    (nameEqM (m := Cost) a b).cost ≤ min a.length b.length + 1 ∧
      (nameEqM (m := Cost) a a).cost = a.length + 1 :=
  ⟨nameEqM_cost_le a b, nameEqM_cost_self a⟩

theorem modNameEqM_val : ∀ (a b : ModName), (modNameEqM (m := Cost) a b).val = modNameEq a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | n1 :: m1, n2 :: m2 => by
      change (match (nameEqM (m := Cost) n1 n2).val with
              | true => modNameEqM (m := Cost) m1 m2
              | false => pure false).val =
        match nameEq n1 n2 with
        | true => modNameEq m1 m2
        | false => false
      rw [nameEqM_val n1 n2]
      cases nameEq n1 n2 with
      | true => exact modNameEqM_val m1 m2
      | false => rfl

private theorem foldr_modName_pos (m : ModName) :
    1 ≤ m.foldr (fun n acc => n.length + 2 + acc) 1 := by
  induction m with
  | nil => decide
  | cons _ _ ih => simp only [List.foldr_cons]; omega

private theorem modNameEqM_cost_le_left : ∀ (a b : ModName),
    (modNameEqM (m := Cost) a b).cost ≤ a.foldr (fun n acc => n.length + 2 + acc) 1
  | [], [] => by decide
  | [], _ :: _ => by show 1 ≤ 1; omega
  | _ :: _, [] => by show 1 ≤ _; simp only [List.foldr_cons]; omega
  | n1 :: m1, n2 :: m2 => by
      have hN := nameEqM_cost_le n1 n2
      change 1 + ((nameEqM (m := Cost) n1 n2).cost +
          (match (nameEqM (m := Cost) n1 n2).val with
           | true => modNameEqM (m := Cost) m1 m2
           | false => pure false).cost) ≤
        (n1 :: m1).foldr (fun n acc => n.length + 2 + acc) 1
      rw [List.foldr_cons]
      cases (nameEqM (m := Cost) n1 n2).val with
      | true =>
          change 1 + ((nameEqM (m := Cost) n1 n2).cost + (modNameEqM (m := Cost) m1 m2).cost) ≤ _
          have ih := modNameEqM_cost_le_left m1 m2
          omega
      | false =>
          change 1 + ((nameEqM (m := Cost) n1 n2).cost + 0) ≤ _
          have hPos := foldr_modName_pos m1
          omega

private theorem modNameEqM_cost_le_right : ∀ (a b : ModName),
    (modNameEqM (m := Cost) a b).cost ≤ b.foldr (fun n acc => n.length + 2 + acc) 1
  | [], [] => by decide
  | [], _ :: _ => by show 1 ≤ _; simp only [List.foldr_cons]; omega
  | _ :: _, [] => by show 1 ≤ 1; omega
  | n1 :: m1, n2 :: m2 => by
      have hN := nameEqM_cost_le n1 n2
      change 1 + ((nameEqM (m := Cost) n1 n2).cost +
          (match (nameEqM (m := Cost) n1 n2).val with
           | true => modNameEqM (m := Cost) m1 m2
           | false => pure false).cost) ≤
        (n2 :: m2).foldr (fun n acc => n.length + 2 + acc) 1
      rw [List.foldr_cons]
      cases (nameEqM (m := Cost) n1 n2).val with
      | true =>
          change 1 + ((nameEqM (m := Cost) n1 n2).cost + (modNameEqM (m := Cost) m1 m2).cost) ≤ _
          have ih := modNameEqM_cost_le_right m1 m2
          omega
      | false =>
          change 1 + ((nameEqM (m := Cost) n1 n2).cost + 0) ≤ _
          have hPos := foldr_modName_pos m2
          omega

private theorem modNameEqM_cost_self : ∀ (a : ModName),
    (modNameEqM (m := Cost) a a).cost = a.foldr (fun n acc => n.length + 2 + acc) 1
  | [] => rfl
  | n :: m => by
      have hVal : (nameEqM (m := Cost) n n).val = true := by
        rw [nameEqM_val]; exact nameEq_true_iff.mpr rfl
      change 1 + ((nameEqM (m := Cost) n n).cost +
          (match (nameEqM (m := Cost) n n).val with
           | true => modNameEqM (m := Cost) m m
           | false => pure false).cost) =
        (n :: m).foldr (fun n acc => n.length + 2 + acc) 1
      rw [hVal]
      change 1 + ((nameEqM (m := Cost) n n).cost + (modNameEqM (m := Cost) m m).cost) = _
      rw [nameEqM_cost_self n, modNameEqM_cost_self m, List.foldr_cons]
      omega

theorem modNameEqM_cost (a b : ModName) :
    (modNameEqM (m := Cost) a b).cost ≤
        min (a.foldr (fun n acc => n.length + 2 + acc) 1)
            (b.foldr (fun n acc => n.length + 2 + acc) 1) ∧
      (modNameEqM (m := Cost) a a).cost = a.foldr (fun n acc => n.length + 2 + acc) 1 := by
  refine ⟨?_, modNameEqM_cost_self a⟩
  have hL := modNameEqM_cost_le_left a b
  have hR := modNameEqM_cost_le_right a b
  omega

end Feijoa.Frontend
