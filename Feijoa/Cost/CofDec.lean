import Feijoa.Cost.Measure
import Feijoa.Cost.Tick
import Feijoa.Rules.CofDec.Sound

/-!
# Step counts proved on the cofibration solver's sources (`Feijoa.Cost.CofDec`, issue #124)

The entailment decider `entailsDec`, the equivalence check `cofEqDec`, the normal form `cofNf` and
the array unifier `cofSolveFast` are the `Id` runs of their `MonadTick` sources in
`Feijoa/Rules/CofDec/Defs.lean`. Run in `Cost`, the same sources count their ticks:
- `_val`: each counted run returns production's value;
- the list helpers take one step per element they look at, plus one;
- `cofSolveFastM` takes at most `C.length * (d + 2) + 1` steps: one per equation, plus one
  `d + 1`-step pass over the unifier for each equation that binds a variable;
- `cofNfM` takes at most `a.size * cofNfBound a` steps, where `cofNfBound a` grows with
  `a.nfCount`, a bound on the number of clauses of the normal form, and `a.nfWidth`, a bound on
  their length. `nfCount` is exponential in the nesting of `∧` over `∨`, as the normal form is;
- `entailsDfsM` takes at most `N * searchWork d aNf Ds` steps, where `N` is the number of
  consistent prefixes the search visits (`consistentPrefixes`: the empty prefix, and each prefix
  `C₁ ++ … ++ Cₖ` with `Cᵢ` a clause of the `i`-th face whose equations `cofSolve` solves) and
  `searchWork` is the most work one visit takes at any level: one `cofSolveFastM` per clause
  of a face, or one check of the goal's clauses at a leaf.

The search bound is in the consistent prefixes, not in the branches of `choices Ds`. A face context
holding `k` copies of `i = 0 ∨ i = 1` has `2 ^ k` branches (`choices_replicate_length`) but
`2 * k + 1` consistent prefixes (checked at `k = 12`) and `searchWork` is `12` for every `k ≥ 1`,
so the bound grows as `12 * (2 * k + 1)`, linearly, while the enumeration #152 replaced, which
visits every branch, grows as `2 ^ k`. At `k = 12` the bound is `300` steps against `4,096`
branches (`consistentPrefixes_copies`), so the bound rules that enumeration out. It does not rule
out exponential time: a context whose faces are mutually consistent, such as `k` faces
`iⱼ = 0 ∨ iⱼ = 1` on distinct variables, has `2 ^ k` consistent branches, and the search visits
each of them.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-! ### Two sum lemmas -/

private theorem sum_le_mul {α : Type} (f : α → Nat) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ k) → (xs.map f).sum ≤ xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
      have h1 := h x List.mem_cons_self
      have h2 := sum_le_mul f k xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem sum_le_sum_add_mul {α : Type} (a b c : α → Nat) (W : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, a x ≤ b x + W * c x) →
      (xs.map a).sum ≤ (xs.map b).sum + W * (xs.map c).sum
  | [], _ => by simp
  | x :: xs, h => by
      have h1 := h x List.mem_cons_self
      have h2 := sum_le_sum_add_mul a b c W xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega

private theorem sum_map_one {α : Type} : ∀ (xs : List α), (xs.map fun _ => 1).sum = xs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_one xs]; omega

/-! ### List helpers -/

theorem listAppendM_cost {α : Type} :
    ∀ (xs ys : List α), (listAppendM (m := Cost) xs ys).cost = xs.length + 1
  | [], _ => rfl
  | x :: xs, ys => by
      simp only [listAppendM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, List.length_cons,
        listAppendM_cost xs ys]
      omega

theorem listAppendM_val {α : Type} :
    ∀ (xs ys : List α), (listAppendM (m := Cost) xs ys).val = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys => by
      simp only [listAppendM, Cost.bind_val, Cost.pure_val, listAppendM_val xs ys, List.cons_append]

theorem listAllM_cost_le {α : Type} (f : α → Cost Bool) :
    ∀ (xs : List α), (listAllM f xs).cost ≤ (xs.map fun x => (f x).cost + 1).sum + 1
  | [] => by simp [listAllM]
  | x :: xs => by
      have ih := listAllM_cost_le f xs
      simp only [listAllM, Cost.bind_cost, Cost.tick_cost, List.map_cons, List.sum_cons]
      split <;> (try simp only [Cost.pure_cost]) <;> omega

theorem listAllM_val {α : Type} (f : α → Cost Bool) :
    ∀ (xs : List α), (listAllM f xs).val = xs.all fun x => (f x).val
  | [] => rfl
  | x :: xs => by
      simp only [listAllM, Cost.bind_val, List.all_cons]
      cases h : (f x).val
      · rfl
      · simp only [Bool.true_and]; exact listAllM_val f xs

theorem listAnyM_cost_le {α : Type} (f : α → Cost Bool) :
    ∀ (xs : List α), (listAnyM f xs).cost ≤ (xs.map fun x => (f x).cost + 1).sum + 1
  | [] => by simp [listAnyM]
  | x :: xs => by
      have ih := listAnyM_cost_le f xs
      simp only [listAnyM, Cost.bind_cost, Cost.tick_cost, List.map_cons, List.sum_cons]
      split <;> (try simp only [Cost.pure_cost]) <;> omega

theorem listAnyM_val {α : Type} (f : α → Cost Bool) :
    ∀ (xs : List α), (listAnyM f xs).val = xs.any fun x => (f x).val
  | [] => rfl
  | x :: xs => by
      simp only [listAnyM, Cost.bind_val, List.any_cons]
      cases h : (f x).val
      · simp only [Bool.false_or]; exact listAnyM_val f xs
      · rfl

theorem keep0M_cost_le {d : Nat} :
    ∀ (C : List (DimEqn (d + 1))), (keep0M (m := Cost) C).cost ≤ C.length + 1
  | [] => by simp [keep0M]
  | e :: C => by
      have ih := keep0M_cost_le C
      simp only [keep0M, Cost.bind_cost, Cost.tick_cost, List.length_cons]
      split <;> (try simp only [Cost.pure_cost]) <;> omega

theorem keep0M_val {d : Nat} :
    ∀ (C : List (DimEqn (d + 1))), (keep0M (m := Cost) C).val = keep0 C
  | [] => rfl
  | e :: C => by
      rw [keep0, List.all_cons, ← keepEqn0_eq]
      simp only [keep0M, Cost.bind_val]
      cases keepEqn0 e
      · rfl
      · simp only [Bool.true_and]; exact keep0M_val C

theorem down0M_cost {d : Nat} :
    ∀ (C : List (DimEqn (d + 1))), (down0M (m := Cost) C).cost = C.length + 1
  | [] => rfl
  | e :: C => by
      simp only [down0M, Cost.bind_cost, Cost.tick_cost, List.length_cons, down0M_cost C]
      split <;> (try simp only [Cost.pure_cost]) <;> omega

theorem down0M_val {d : Nat} :
    ∀ (C : List (DimEqn (d + 1))), (down0M (m := Cost) C).val = down0 C
  | [] => rfl
  | e :: C => by
      rw [down0, List.filterMap_cons, ← edown0Flat_eq]
      simp only [down0M, Cost.bind_val]
      cases edown0Flat e
      · exact down0M_val C
      · exact congrArg _ (down0M_val C)

theorem keepDown0M_cost_le {d : Nat} :
    ∀ (xs : List (List (DimEqn (d + 1)))),
      (keepDown0M (m := Cost) xs).cost ≤ (xs.map fun C => 2 * C.length + 3).sum + 1
  | [] => by simp [keepDown0M]
  | C :: xs => by
      have ih := keepDown0M_cost_le xs
      have hk := keep0M_cost_le C
      simp only [keepDown0M, Cost.bind_cost, Cost.tick_cost, List.map_cons, List.sum_cons]
      split
      · simp only [Cost.bind_cost, Cost.pure_cost, down0M_cost]; omega
      · simp only [Cost.pure_cost]; omega

theorem keepDown0M_val {d : Nat} :
    ∀ (xs : List (List (DimEqn (d + 1)))),
      (keepDown0M (m := Cost) xs).val = (xs.filter keep0).map down0
  | [] => rfl
  | C :: xs => by
      simp only [keepDown0M, Cost.bind_val, keep0M_val, List.filter_cons]
      cases keep0 C
      · simp only [Bool.false_eq_true, ↓reduceIte, Cost.pure_val]; exact keepDown0M_val xs
      · simp only [↓reduceIte, Cost.bind_val, Cost.pure_val, down0M_val, keepDown0M_val xs,
          List.map_cons]

theorem prefixOntoM_cost {α : Type} (C : List α) :
    ∀ (ys rest : List (List α)),
      (prefixOntoM (m := Cost) C ys rest).cost = ys.length * (C.length + 2) + 1
  | [], _ => by simp [prefixOntoM]
  | C' :: ys, rest => by
      simp only [prefixOntoM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, listAppendM_cost,
        prefixOntoM_cost C ys rest, List.length_cons, Nat.succ_mul]
      omega

theorem prefixOntoM_val {α : Type} (C : List α) :
    ∀ (ys rest : List (List α)),
      (prefixOntoM (m := Cost) C ys rest).val = ys.map (C ++ ·) ++ rest
  | [], _ => rfl
  | C' :: ys, rest => by
      simp only [prefixOntoM, Cost.bind_val, Cost.pure_val, listAppendM_val,
        prefixOntoM_val C ys rest, List.map_cons, List.cons_append]

theorem productM_cost {α : Type} :
    ∀ (xs ys : List (List α)),
      (productM (m := Cost) xs ys).cost = (xs.map fun C => ys.length * (C.length + 2) + 2).sum + 1
  | [], _ => rfl
  | C :: xs, ys => by
      simp only [productM, Cost.bind_cost, Cost.tick_cost, prefixOntoM_cost,
        productM_cost xs ys, List.map_cons, List.sum_cons]
      omega

theorem productM_val {α : Type} :
    ∀ (xs ys : List (List α)),
      (productM (m := Cost) xs ys).val = xs.flatMap fun C => ys.map (C ++ ·)
  | [], _ => rfl
  | C :: xs, ys => by
      simp only [productM, Cost.bind_val, prefixOntoM_val, productM_val xs ys, List.flatMap_cons]

/-! ### The normal form `cofNf` -/

/-- A bound on the number of clauses of `cofNf a` (`cofNf_length_le`). -/
def _root_.Feijoa.Syntax.Cof.nfCount {d : Nat} : Cof d → Nat
  | .ceq _ _ => 1
  | .cor a b => a.nfCount + b.nfCount
  | .cand a b => a.nfCount * b.nfCount
  | .call a => a.nfCount

/-- A bound on the length of each clause of `cofNf a` (`cofNf_clause_le`). -/
def _root_.Feijoa.Syntax.Cof.nfWidth {d : Nat} : Cof d → Nat
  | .ceq _ _ => 1
  | .cor a b => max a.nfWidth b.nfWidth
  | .cand a b => a.nfWidth + b.nfWidth
  | .call a => a.nfWidth

/-- The steps `cofNfM` spends at one node of `a` or below, at most (`cofNfM_cost_le`). -/
def cofNfBound {d : Nat} (a : Cof d) : Nat := a.nfCount * (2 * a.nfWidth + 6)

theorem _root_.Feijoa.Syntax.Cof.nfCount_pos {d : Nat} (a : Cof d) : 1 ≤ a.nfCount := by
  induction a with
  | ceq => exact Nat.le_refl 1
  | cor a _ iha _ => exact Nat.le_trans iha (Nat.le_add_right _ _)
  | cand a b iha ihb => exact Nat.mul_le_mul iha ihb
  | call a iha => exact iha

theorem cofNf_length_le {d : Nat} : ∀ (a : Cof d), (cofNf a).length ≤ a.nfCount
  | .ceq _ _ => by rw [cofNf_ceq]; exact Nat.le_refl _
  | .cor a b => by
      rw [cofNf_cor, List.length_append]
      exact Nat.add_le_add (cofNf_length_le a) (cofNf_length_le b)
  | .cand a b => by
      rw [cofNf_cand, List.length_flatMap]
      simp only [List.length_map]
      refine Nat.le_trans (sum_le_mul _ (cofNf b).length _ fun _ _ => Nat.le_refl _) ?_
      exact Nat.mul_le_mul (cofNf_length_le a) (cofNf_length_le b)
  | .call a => by
      rw [cofNf_call, List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (cofNf_length_le a)

theorem cofNf_clause_le {d : Nat} : ∀ (a : Cof d), ∀ C ∈ cofNf a, C.length ≤ a.nfWidth
  | .ceq _ _, C, h => by
      rw [cofNf_ceq, List.mem_singleton] at h; subst h; exact Nat.le_refl _
  | .cor a b, C, h => by
      rw [cofNf_cor, List.mem_append] at h
      rcases h with h | h
      · exact Nat.le_trans (cofNf_clause_le a C h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (cofNf_clause_le b C h) (Nat.le_max_right _ _)
  | .cand a b, C, h => by
      rw [cofNf_cand, List.mem_flatMap] at h
      rcases h with ⟨C1, h1, h⟩
      rw [List.mem_map] at h
      rcases h with ⟨C2, h2, rfl⟩
      rw [List.length_append]
      exact Nat.add_le_add (cofNf_clause_le a C1 h1) (cofNf_clause_le b C2 h2)
  | .call a, C, h => by
      rw [cofNf_call, List.mem_map] at h
      rcases h with ⟨C0, h0, rfl⟩
      have := cofNf_clause_le a C0 (List.mem_filter.mp h0).1
      exact Nat.le_trans (List.length_filterMap_le _ _) this

theorem cofNfM_val {d : Nat} : ∀ (a : Cof d), (cofNfM (m := Cost) a).val = cofNf a
  | .ceq _ _ => rfl
  | .cor a b => by
      simp only [cofNfM, Cost.bind_val, listAppendM_val, cofNfM_val a, cofNfM_val b, cofNf_cor]
  | .cand a b => by
      simp only [cofNfM, Cost.bind_val, productM_val, cofNfM_val a, cofNfM_val b, cofNf_cand]
  | .call a => by
      simp only [cofNfM, Cost.bind_val, keepDown0M_val, cofNfM_val a, cofNf_call]

private theorem cofNfBound_mono {d d' : Nat} (a : Cof d) (b : Cof d')
    (hN : a.nfCount ≤ b.nfCount) (hW : a.nfWidth ≤ b.nfWidth) : cofNfBound a ≤ cofNfBound b :=
  Nat.mul_le_mul hN (by omega)

/-- `cofNf` takes at most `cofNfBound a` steps per node of `a`. The bound is exponential in the
    nesting of `∧` over `∨`, as the normal form's size is. -/
theorem cofNfM_cost_le {d : Nat} :
    ∀ (a : Cof d), (cofNfM (m := Cost) a).cost ≤ a.size * cofNfBound a
  | .ceq _ _ => by
      simp only [cofNfM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Cof.size, cofNfBound,
        Cof.nfCount, Cof.nfWidth]
      omega
  | .cor a b => by
      have ha := cofNfM_cost_le a
      have hb := cofNfM_cost_le b
      have hBa : cofNfBound a ≤ cofNfBound (.cor a b) :=
        cofNfBound_mono _ _ (by simp only [Cof.nfCount]; omega)
          (by simp only [Cof.nfWidth]; omega)
      have hBb : cofNfBound b ≤ cofNfBound (.cor a b) :=
        cofNfBound_mono _ _ (by simp only [Cof.nfCount]; omega)
          (by simp only [Cof.nfWidth]; omega)
      have hA := cofNf_length_le a
      have hN : (cofNf a).length + 2 ≤ cofNfBound (.cor a b) := by
        have h1 := Cof.nfCount_pos b
        have : (Cof.cor a b).nfCount * 2 ≤ cofNfBound (.cor a b) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [Cof.nfCount] at this ⊢
        omega
      simp only [cofNfM, Cost.bind_cost, Cost.tick_cost, listAppendM_cost, cofNfM_val, Cof.size]
      have := Nat.mul_le_mul_left a.size hBa
      have := Nat.mul_le_mul_left b.size hBb
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | .cand a b => by
      have ha := cofNfM_cost_le a
      have hb := cofNfM_cost_le b
      have hNa := Cof.nfCount_pos a
      have hNb := Cof.nfCount_pos b
      have hcount_a : a.nfCount ≤ (Cof.cand a b).nfCount := by
        simp only [Cof.nfCount]; exact Nat.le_mul_of_pos_right _ hNb
      have hcount_b : b.nfCount ≤ (Cof.cand a b).nfCount := by
        simp only [Cof.nfCount]; exact Nat.le_mul_of_pos_left _ hNa
      have hBa : cofNfBound a ≤ cofNfBound (.cand a b) :=
        cofNfBound_mono _ _ hcount_a (by simp only [Cof.nfWidth]; omega)
      have hBb : cofNfBound b ≤ cofNfBound (.cand a b) :=
        cofNfBound_mono _ _ hcount_b (by simp only [Cof.nfWidth]; omega)
      -- the product's own steps
      have hprod : ((cofNf a).map fun C => (cofNf b).length * (C.length + 2) + 2).sum + 2 ≤
          cofNfBound (.cand a b) := by
        have h1 := sum_le_mul (fun C => (cofNf b).length * (C.length + 2) + 2)
          (b.nfCount * (a.nfWidth + 2) + 2) (cofNf a) fun C hC => by
            have := cofNf_clause_le a C hC
            have := Nat.mul_le_mul (cofNf_length_le b) (Nat.add_le_add_right this 2)
            omega
        have h2 := Nat.mul_le_mul_right (b.nfCount * (a.nfWidth + 2) + 2) (cofNf_length_le a)
        have h3 : a.nfCount * (b.nfCount * (a.nfWidth + 2) + 2) + 2 ≤ cofNfBound (.cand a b) := by
          have hNa' : a.nfCount ≤ a.nfCount * b.nfCount := hcount_a
          have hN1 : 1 ≤ a.nfCount * b.nfCount := Nat.mul_le_mul hNa hNb
          have e1 : a.nfCount * (b.nfCount * (a.nfWidth + 2) + 2) =
              (a.nfCount * b.nfCount) * (a.nfWidth + 2) + 2 * a.nfCount := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 2]
          have hmono : (a.nfCount * b.nfCount) * (a.nfWidth + 6) ≤
              (a.nfCount * b.nfCount) * (2 * (a.nfWidth + b.nfWidth) + 6) :=
            Nat.mul_le_mul_left _ (by omega)
          have hexp : (a.nfCount * b.nfCount) * (a.nfWidth + 6) =
              (a.nfCount * b.nfCount) * (a.nfWidth + 2) + 4 * (a.nfCount * b.nfCount) := by
            rw [show a.nfWidth + 6 = (a.nfWidth + 2) + 4 by omega, Nat.mul_add, Nat.mul_comm _ 4]
          simp only [cofNfBound, Cof.nfCount, Cof.nfWidth]
          rw [e1]
          omega
        omega
      simp only [cofNfM, Cost.bind_cost, Cost.tick_cost, productM_cost, cofNfM_val, Cof.size]
      have := Nat.mul_le_mul_left a.size hBa
      have := Nat.mul_le_mul_left b.size hBb
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | .call a => by
      have ha := cofNfM_cost_le a
      have hBa : cofNfBound a ≤ cofNfBound (.call a) := Nat.le_refl _
      have hkd : ((cofNf a).map fun C => 2 * C.length + 3).sum + 2 ≤ cofNfBound (.call a) := by
        have h1 := sum_le_mul (fun C => 2 * C.length + 3) (2 * a.nfWidth + 3) (cofNf a)
          fun C hC => by have := cofNf_clause_le a C hC; omega
        have h2 := Nat.mul_le_mul_right (2 * a.nfWidth + 3) (cofNf_length_le a)
        have hN := Cof.nfCount_pos a
        have h3 : a.nfCount * (2 * a.nfWidth + 3) + 2 ≤ cofNfBound (.call a) := by
          have e : a.nfCount * (2 * a.nfWidth + 6) =
              a.nfCount * (2 * a.nfWidth + 3) + a.nfCount * 3 := by
            rw [← Nat.mul_add]
          simp only [cofNfBound, Cof.nfCount, Cof.nfWidth]
          omega
        omega
      have hk := keepDown0M_cost_le (cofNfM (m := Cost) a).val
      rw [cofNfM_val] at hk
      simp only [cofNfM, Cost.bind_cost, Cost.tick_cost, Cof.size]
      rw [cofNfM_val]
      have := Nat.mul_le_mul_left a.size hBa
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem cofNfListM_cost {d : Nat} :
    ∀ (Φ : FaceCtx d),
      (cofNfListM (m := Cost) Φ).cost = (Φ.map fun φ => (cofNfM (m := Cost) φ).cost + 1).sum + 1
  | [] => rfl
  | φ :: Φ => by
      simp only [cofNfListM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, cofNfListM_cost Φ,
        List.map_cons, List.sum_cons]
      omega

theorem cofNfListM_val {d : Nat} :
    ∀ (Φ : FaceCtx d), (cofNfListM (m := Cost) Φ).val = Φ.map cofNf
  | [] => rfl
  | φ :: Φ => by
      simp only [cofNfListM, Cost.bind_val, Cost.pure_val, cofNfM_val, cofNfListM_val Φ,
        List.map_cons]

/-! ### The array unifier -/

theorem mkUnifierIdLoopM_cost (d : Nat) :
    ∀ (rem : Nat) (acc : Array (Dim d)) (h : acc.size + rem = d),
      (mkUnifierIdLoopM (m := Cost) d rem acc h).cost = rem + 1
  | 0, _, _ => rfl
  | rem + 1, acc, _ => by
      simp only [mkUnifierIdLoopM, Cost.bind_cost, Cost.tick_cost, mkUnifierIdLoopM_cost d rem]
      omega

theorem mkUnifierIdLoopM_val (d : Nat) :
    ∀ (rem : Nat) (acc : Array (Dim d)) (h : acc.size + rem = d),
      (mkUnifierIdLoopM (m := Cost) d rem acc h).val = mkUnifierIdLoop d rem acc h
  | 0, _, _ => rfl
  | rem + 1, acc, _ => mkUnifierIdLoopM_val d rem (acc.push (.var ⟨acc.size, by omega⟩)) _

theorem DimUnifier.idM_cost (d : Nat) : (DimUnifier.idM (m := Cost) d).cost = d + 1 := by
  simp only [DimUnifier.idM, Cost.bind_cost, Cost.pure_cost, mkUnifierIdLoopM_cost]

theorem DimUnifier.idM_val (d : Nat) : (DimUnifier.idM (m := Cost) d).val = DimUnifier.id d := by
  have h := DimUnifier.id_vals d
  simp only [DimUnifier.idM, Cost.bind_val, Cost.pure_val, mkUnifierIdLoopM_val]
  cases hθ : DimUnifier.id d with
  | mk vals hsize => rw [hθ] at h; simp only at h; subst h; rfl

theorem assignUnifierLoopM_cost {d : Nat} (n : Fin d) (t : Dim d) :
    ∀ (k : Nat) (vals : Array (Dim d)) (hsize : vals.size = d) (hk : k ≤ d),
      (assignUnifierLoopM (m := Cost) n t k vals hsize hk).cost = k + 1
  | 0, _, _, _ => rfl
  | k + 1, vals, hsize, hk => by
      simp only [assignUnifierLoopM, Cost.bind_cost, Cost.tick_cost]
      split
      · split
        · rw [assignUnifierLoopM_cost n t k]; omega
        · rw [assignUnifierLoopM_cost n t k]; omega
      · rw [assignUnifierLoopM_cost n t k]; omega

theorem assignUnifierLoopM_val {d : Nat} (n : Fin d) (t : Dim d) :
    ∀ (k : Nat) (vals : Array (Dim d)) (hsize : vals.size = d) (hk : k ≤ d),
      (assignUnifierLoopM (m := Cost) n t k vals hsize hk).val =
        Id.run (assignUnifierLoopM n t k vals hsize hk)
  | 0, _, _, _ => rfl
  | k + 1, vals, hsize, hk => by
      have hlt : k < vals.size := by omega
      have e2 : Id.run (assignUnifierLoopM n t (k + 1) vals hsize hk) =
          Id.run (match vals[k] with
            | .var mv =>
                if mv.val = n.val then
                  assignUnifierLoopM n t k (vals.set k t) (by simp [hsize]) (by omega)
                else assignUnifierLoopM n t k vals hsize (by omega)
            | _ => assignUnifierLoopM n t k vals hsize (by omega)) := rfl
      rw [e2]
      simp only [assignUnifierLoopM, Cost.bind_val]
      cases vals[k] with
      | zero => exact assignUnifierLoopM_val n t k vals hsize _
      | one => exact assignUnifierLoopM_val n t k vals hsize _
      | var mv =>
          by_cases h : mv.val = n.val
          · simp only [h, ↓reduceIte]; exact assignUnifierLoopM_val n t k _ _ _
          · simp only [h, ↓reduceIte]; exact assignUnifierLoopM_val n t k _ _ _

theorem DimUnifier.assignM_cost {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) :
    (θ.assignM (m := Cost) n t).cost = d + 1 := by
  simp only [DimUnifier.assignM, Cost.bind_cost, Cost.pure_cost, assignUnifierLoopM_cost]

theorem DimUnifier.assignM_val {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) :
    (θ.assignM (m := Cost) n t).val = θ.assign n t := by
  simp only [DimUnifier.assignM, Cost.bind_val, Cost.pure_val, assignUnifierLoopM_val]
  rfl

theorem cofSolveFastM_cost_le {d : Nat} :
    ∀ (θ : DimUnifier d) (C : List (DimEqn d)),
      (cofSolveFastM (m := Cost) θ C).cost ≤ C.length * (d + 2) + 1
  | _, [] => by simp [cofSolveFastM]
  | θ, (r, s) :: rest => by
      have ih := fun θ' => cofSolveFastM_cost_le θ' rest
      simp only [cofSolveFastM, Cost.bind_cost, Cost.tick_cost, List.length_cons, Nat.succ_mul]
      split
      · have := ih θ; omega
      · split
        all_goals (try simp only [Cost.bind_cost, Cost.pure_cost, DimUnifier.assignM_cost])
        all_goals first
          | omega
          | (have := ih θ; omega)
          | (refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _) _) _) ?_; omega)

theorem cofSolveFastM_val {d : Nat} :
    ∀ (θ : DimUnifier d) (C : List (DimEqn d)),
      (cofSolveFastM (m := Cost) θ C).val = cofSolveFast θ C
  | _, [] => rfl
  | θ, (r, s) :: rest => by
      rw [cofSolveFast_cons]
      simp only [cofSolveFastM, Cost.bind_val]
      cases dimEqb (θ.substDim r) (θ.substDim s)
      · cases θ.substDim r <;> cases θ.substDim s <;>
          simp only [Cost.bind_val, Cost.pure_val, DimUnifier.assignM_val] <;>
          exact cofSolveFastM_val _ rest
      · exact cofSolveFastM_val θ rest

/-! ### The search -/

theorem goalSatisfiedM_cost_le {d : Nat} (aNf : List (List (DimEqn d))) (θ : DimUnifier d) :
    (goalSatisfiedM (m := Cost) aNf θ).cost ≤ (aNf.map fun D => D.length + 2).sum + 1 := by
  refine Nat.le_trans (listAnyM_cost_le _ aNf) ?_
  have : ∀ D ∈ aNf, (listAllM (m := Cost)
      (fun e => pure (dimEqb (θ.substDim e.1) (θ.substDim e.2))) D).cost + 1 ≤ D.length + 2 := by
    intro D _
    have h := listAllM_cost_le
      (fun e : DimEqn d => (pure (dimEqb (θ.substDim e.1) (θ.substDim e.2)) : Cost Bool)) D
    simp only [Cost.pure_cost, Nat.zero_add] at h
    have hs := sum_map_one D
    omega
  have h2 := sum_le_sum_add_mul _ (fun D : List (DimEqn d) => D.length + 2) (fun _ => 0) 0 aNf
    (fun D hD => by have := this D hD; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at h2
  omega

theorem goalSatisfiedM_val {d : Nat} (aNf : List (List (DimEqn d))) (θ : DimUnifier d) :
    (goalSatisfiedM (m := Cost) aNf θ).val = goalSatisfied aNf θ := by
  show (listAnyM (m := Cost) _ aNf).val = Id.run (listAnyM _ aNf)
  rw [listAnyM_val, listAnyM_id]
  congr 1; funext D
  rw [listAllM_val, listAllM_id]
  rfl

/-- The consistent prefixes the search visits below the solved prefix `pre`, whose unifier is
    `θ`: `pre` itself, and, for each clause `C` of the next face's normal form that `cofSolve θ`
    solves, those below `pre ++ C` (`consistentPrefixes_solvable`). -/
def consistentPrefixes {d : Nat} (θ : DSub d d) (pre : List (DimEqn d)) :
    List (List (List (DimEqn d))) → List (List (DimEqn d))
  | [] => [pre]
  | D :: Ds => pre :: D.flatMap fun C =>
      match cofSolve θ C with
      | none => []
      | some θ' => consistentPrefixes θ' (pre ++ C) Ds

/-- Every prefix `consistentPrefixes` lists from the identity is solvable. -/
theorem consistentPrefixes_solvable {d : Nat} :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DSub d d) (pre : List (DimEqn d)),
      cofSolve DSub.id pre = some θ →
        ∀ C ∈ consistentPrefixes θ pre Ds, (cofSolve DSub.id C).isSome
  | [], θ, pre, h, C, hC => by
      rw [consistentPrefixes, List.mem_singleton] at hC; subst hC; rw [h]; rfl
  | D :: Ds, θ, pre, h, C, hC => by
      rw [consistentPrefixes, List.mem_cons] at hC
      rcases hC with rfl | hC
      · rw [h]; rfl
      · rw [List.mem_flatMap] at hC
        rcases hC with ⟨C0, _, hC⟩
        cases hs : cofSolve θ C0 with
        | none => rw [hs] at hC; simp at hC
        | some θ' =>
            rw [hs] at hC
            refine consistentPrefixes_solvable Ds θ' (pre ++ C0) ?_ C hC
            rw [cofSolve_append, h, Option.bind_some, hs]

theorem consistentPrefixes_length {d : Nat} :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DSub d d) (pre pre' : List (DimEqn d)),
      (consistentPrefixes θ pre Ds).length = (consistentPrefixes θ pre' Ds).length
  | [], _, _, _ => rfl
  | D :: Ds, θ, pre, pre' => by
      simp only [consistentPrefixes, List.length_cons, List.length_flatMap]
      congr 2
      refine List.map_congr_left fun C _ => ?_
      cases cofSolve θ C with
      | none => rfl
      | some θ' => exact consistentPrefixes_length Ds θ' _ _

/-- The most work one visit takes at any level of the search: at a face, one step for the
    visit and one for the end of its clauses, and for each clause `C` one step and one
    `cofSolveFastM` (`C.length * (d + 2) + 1`); at a leaf, one step and one `goalSatisfiedM`.
    A visit to a consistent prefix runs one level only (or the leaf), so the bound takes the
    maximum over levels, not their sum. -/
def searchWork (d : Nat) (aNf : List (List (DimEqn d))) :
    List (List (List (DimEqn d))) → Nat
  | [] => (aNf.map fun D => D.length + 2).sum + 2
  | D :: Ds => max ((D.map fun C => C.length * (d + 2) + 2).sum + 2) (searchWork d aNf Ds)

/-- The search visits each consistent prefix once and spends at most `searchWork` steps there.
    The bound does not hold for an enumeration of every branch of `choices Ds`: on twelve
    copies of `i = 0 ∨ i = 1` it is below the number of branches (`consistentPrefixes_copies`). It does not rule out exponential time either: when the faces'
    clauses are mutually consistent, as for `iⱼ = 0 ∨ iⱼ = 1` on `k` distinct variables, there are
    `2 ^ k` consistent prefixes. -/
theorem entailsDfsM_cost_le {d : Nat} (aNf : List (List (DimEqn d))) :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d),
      (entailsDfsM (m := Cost) aNf Ds θ).cost ≤
        (consistentPrefixes θ.toDSub [] Ds).length * searchWork d aNf Ds
  | [], θ => by
      have := goalSatisfiedM_cost_le aNf θ
      simp only [entailsDfsM, Cost.bind_cost, Cost.tick_cost, consistentPrefixes, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.one_mul, searchWork]
      omega
  | D :: Ds, θ => by
      have ih := fun θ' => entailsDfsM_cost_le aNf Ds θ'
      generalize hWdef : searchWork d aNf (D :: Ds) = W
      have hW : searchWork d aNf Ds ≤ W := by
        rw [← hWdef, searchWork]; exact Nat.le_max_right _ _
      -- the number of consistent prefixes below `C`
      let nC : List (DimEqn d) → Nat := fun C =>
        match cofSolveFast θ C with
        | none => 0
        | some θ' => (consistentPrefixes θ'.toDSub [] Ds).length
      have hN : (consistentPrefixes θ.toDSub [] (D :: Ds)).length = 1 + (D.map nC).sum := by
        simp only [consistentPrefixes, List.length_cons, List.length_flatMap]
        rw [Nat.add_comm]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun C _ => ?_)
        have hmap := cofSolveFast_map_toDSub θ C
        simp only [nC]
        cases hs : cofSolveFast θ C with
        | none => rw [hs] at hmap; rw [← hmap]; rfl
        | some θ' =>
            rw [hs] at hmap; rw [← hmap]
            exact consistentPrefixes_length Ds _ _ _
      have hclause : ∀ C ∈ D,
          (do
            match ← cofSolveFastM (m := Cost) θ C with
            | none => pure true
            | some θ' => entailsDfsM aNf Ds θ' : Cost Bool).cost + 1 ≤
            (C.length * (d + 2) + 2) + W * nC C := by
        intro C _
        have hs := cofSolveFastM_cost_le θ C
        simp only [Cost.bind_cost, cofSolveFastM_val, nC]
        cases cofSolveFast θ C with
        | none => simp only [Cost.pure_cost, Nat.mul_zero]; omega
        | some θ' =>
            dsimp only
            have := ih θ'
            have := Nat.mul_le_mul_left (consistentPrefixes θ'.toDSub [] Ds).length hW
            rw [Nat.mul_comm W]
            omega
      have hlevel : (D.map fun C => C.length * (d + 2) + 2).sum + 2 ≤ W := by
        rw [← hWdef, searchWork]; exact Nat.le_max_left _ _
      simp only [entailsDfsM, Cost.bind_cost, Cost.tick_cost]
      rw [hN, Nat.add_mul, Nat.one_mul]
      refine Nat.le_trans (Nat.add_le_add_left (listAllM_cost_le _ D) 1) ?_
      refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right
        (sum_le_sum_add_mul _ (fun C => C.length * (d + 2) + 2) nC W D
          fun C hC => hclause C hC) 1) 1) ?_
      have : W * (D.map nC).sum = (D.map nC).sum * W := Nat.mul_comm _ _
      omega

theorem entailsDfsM_val {d : Nat} (aNf : List (List (DimEqn d))) :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d),
      (entailsDfsM (m := Cost) aNf Ds θ).val = entailsDfs aNf Ds θ
  | [], θ => goalSatisfiedM_val aNf θ
  | D :: Ds, θ => by
      rw [entailsDfs_cons]
      simp only [entailsDfsM, Cost.bind_val]
      rw [listAllM_val]
      congr 1; funext C
      simp only [Cost.bind_val, cofSolveFastM_val]
      cases cofSolveFast θ C with
      | none => rfl
      | some θ' => exact entailsDfsM_val aNf Ds θ'

/-! ### The decider -/

theorem entailsDecM_val {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    (entailsDecM (m := Cost) d Φ a).val = entailsDec d Φ a := by
  rw [entailsDec_def, entailsFast_def]
  simp only [entailsDecM, entailsFastM, Cost.bind_val, cofNfM_val, cofNfListM_val,
    DimUnifier.idM_val, entailsDfsM_val]

/-- `entailsDec` computes the normal forms of the goal and of each face once (`cofNfM_cost_le`),
    builds the identity unifier (`d + 1` steps), and searches (`entailsDfsM_cost_le`). -/
theorem entailsDecM_cost_le {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    (entailsDecM (m := Cost) d Φ a).cost ≤
      ((a :: Φ).map fun φ => φ.size * cofNfBound φ + 1).sum + d + 2 +
        (consistentPrefixes DSub.id [] (Φ.map cofNf)).length *
          searchWork d (cofNf a) (Φ.map cofNf) := by
  have ha := cofNfM_cost_le a
  have hΦ : (Φ.map fun φ => (cofNfM (m := Cost) φ).cost + 1).sum ≤
      (Φ.map fun φ => φ.size * cofNfBound φ + 1).sum := by
    have := sum_le_sum_add_mul (fun φ => (cofNfM (m := Cost) φ).cost + 1)
      (fun φ => φ.size * cofNfBound φ + 1) (fun _ => 0) 0 Φ
      (fun φ _ => by have := cofNfM_cost_le φ; omega)
    simpa using this
  have hs := entailsDfsM_cost_le (cofNf a) (Φ.map cofNf) (DimUnifier.id d)
  rw [DimUnifier.toDSub_id] at hs
  simp only [entailsDecM, entailsFastM, Cost.bind_cost, Cost.tick_cost, cofNfListM_cost,
    DimUnifier.idM_cost, cofNfM_val, cofNfListM_val, DimUnifier.idM_val, List.map_cons,
    List.sum_cons]
  omega

theorem entailsFastM_val {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    (entailsFastM (m := Cost) d Φ a).val = entailsFast d Φ a :=
  entailsDecM_val Φ a

theorem entailsFastM_cost_le {d : Nat} (Φ : FaceCtx d) (a : Cof d) :
    (entailsFastM (m := Cost) d Φ a).cost ≤
      ((a :: Φ).map fun φ => φ.size * cofNfBound φ + 1).sum + d + 2 +
        (consistentPrefixes DSub.id [] (Φ.map cofNf)).length *
          searchWork d (cofNf a) (Φ.map cofNf) :=
  entailsDecM_cost_le Φ a

theorem cofEqDecM_val {d : Nat} (Φ : FaceCtx d) (a b : Cof d) :
    (cofEqDecM (m := Cost) d Φ a b).val = cofEqDec d Φ a b := by
  rw [cofEqDec_def]
  simp only [cofEqDecM, Cost.bind_val, entailsDecM_val]
  cases entailsDec d (a :: Φ) b
  · rfl
  · simp only [Bool.true_and]; exact entailsDecM_val _ _

/-- `cofEqDec` takes one step and its two entailments, the second only when the first holds. -/
theorem cofEqDecM_cost_le {d : Nat} (Φ : FaceCtx d) (a b : Cof d) :
    (cofEqDecM (m := Cost) d Φ a b).cost ≤
      1 + (entailsDecM (m := Cost) d (a :: Φ) b).cost + (entailsDecM (m := Cost) d (b :: Φ) a).cost := by
  simp only [cofEqDecM, Cost.bind_cost, Cost.tick_cost]
  split <;> (try simp only [Cost.pure_cost]) <;> omega

/-! ### Conversion's branches (issue #321) -/

theorem listFoldrM_cost_le {α β : Type} (f : α → β → Cost β) (init : β) (g : α → Nat)
    (hg : ∀ x b, (f x b).cost ≤ g x) :
    ∀ (xs : List α), (listFoldrM f init xs).cost ≤ (xs.map fun x => g x + 1).sum + 1
  | [] => by simp [listFoldrM]
  | x :: xs => by
      have ih := listFoldrM_cost_le f init g hg xs
      have := hg x (listFoldrM f init xs).val
      simp only [listFoldrM, Cost.bind_cost, Cost.tick_cost, List.map_cons, List.sum_cons]
      omega

theorem listFoldrM_val {α β : Type} (f : α → β → Cost β) (init : β) :
    ∀ (xs : List α), (listFoldrM f init xs).val = xs.foldr (fun x acc => (f x acc).val) init
  | [] => rfl
  | x :: xs => by
      simp only [listFoldrM, Cost.bind_val, List.foldr_cons]
      rw [listFoldrM_val f init xs]

theorem consistentSubstsM_val {d : Nat} :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d) (rest : List (DSub d d)),
      (consistentSubstsM (m := Cost) Ds θ rest).val = Id.run (consistentSubstsM Ds θ rest)
  | [], _, _ => rfl
  | D :: Ds, θ, rest => by
      rw [consistentSubstsM_id_cons]
      simp only [consistentSubstsM, Cost.bind_val]
      rw [listFoldrM_val]
      congr 1; funext C acc
      simp only [Cost.bind_val, cofSolveFastM_val]
      cases cofSolveFast θ C with
      | none => rfl
      | some θ' => exact consistentSubstsM_val Ds θ' acc

/-- The search visits each consistent prefix once and spends at most `searchWork d []` steps
    there, as `entailsDfsM` does with an empty goal (`entailsDfsM_cost_le`). The bound does not
    hold for an enumeration of every branch of `choices Ds` (`consistentSubstsM_copies`). It does
    not rule out exponential time: when the faces' clauses are mutually consistent, as for
    `iⱼ = 0 ∨ iⱼ = 1` on `k` distinct variables, there are `2 ^ k` consistent prefixes and as many
    unifiers in the result, and conversion compares the two sides once under each. It counts an
    array read as one step, so it says nothing about the time of the `DSub` closure chains the
    reference `cofSolve` builds. -/
theorem consistentSubstsM_cost_le {d : Nat} :
    ∀ (Ds : List (List (List (DimEqn d)))) (θ : DimUnifier d) (rest : List (DSub d d)),
      (consistentSubstsM (m := Cost) Ds θ rest).cost ≤
        (consistentPrefixes θ.toDSub [] Ds).length * searchWork d [] Ds
  | [], θ, rest => by
      simp [consistentSubstsM, consistentPrefixes, searchWork]
  | D :: Ds, θ, rest => by
      have ih := fun θ' acc => consistentSubstsM_cost_le Ds θ' acc
      generalize hWdef : searchWork d [] (D :: Ds) = W
      have hW : searchWork d [] Ds ≤ W := by
        rw [← hWdef]; simp only [searchWork, List.map_cons, List.sum_cons]; omega
      -- the number of consistent prefixes below `C`
      let nC : List (DimEqn d) → Nat := fun C =>
        match cofSolveFast θ C with
        | none => 0
        | some θ' => (consistentPrefixes θ'.toDSub [] Ds).length
      have hN : (consistentPrefixes θ.toDSub [] (D :: Ds)).length = 1 + (D.map nC).sum := by
        simp only [consistentPrefixes, List.length_cons, List.length_flatMap]
        rw [Nat.add_comm]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun C _ => ?_)
        have hmap := cofSolveFast_map_toDSub θ C
        simp only [nC]
        cases hs : cofSolveFast θ C with
        | none => rw [hs] at hmap; rw [← hmap]; rfl
        | some θ' =>
            rw [hs] at hmap; rw [← hmap]
            exact consistentPrefixes_length Ds _ _ _
      have hclause : ∀ (C : List (DimEqn d)) (acc : List (DSub d d)),
          (do
            match ← cofSolveFastM (m := Cost) θ C with
            | none => pure acc
            | some θ' => consistentSubstsM Ds θ' acc : Cost (List (DSub d d))).cost ≤
            (C.length * (d + 2) + 1) + W * nC C := by
        intro C acc
        have hs := cofSolveFastM_cost_le θ C
        simp only [Cost.bind_cost, cofSolveFastM_val, nC]
        cases cofSolveFast θ C with
        | none => simp only [Cost.pure_cost, Nat.mul_zero]; omega
        | some θ' =>
            dsimp only
            have := ih θ' acc
            have := Nat.mul_le_mul_left (consistentPrefixes θ'.toDSub [] Ds).length hW
            rw [Nat.mul_comm W]
            omega
      have hlevel : (D.map fun C => C.length * (d + 2) + 2).sum + 2 ≤ W := by
        rw [← hWdef]; simp only [searchWork, List.map_cons, List.sum_cons]; omega
      simp only [consistentSubstsM, Cost.bind_cost, Cost.tick_cost]
      rw [hN, Nat.add_mul, Nat.one_mul]
      refine Nat.le_trans (Nat.add_le_add_left
        (listFoldrM_cost_le _ rest (fun C => (C.length * (d + 2) + 1) + W * nC C) hclause D) 1) ?_
      have hsum := sum_le_sum_add_mul (fun C => (C.length * (d + 2) + 1) + W * nC C + 1)
        (fun C => C.length * (d + 2) + 2) nC W D (fun C _ => by omega)
      have : W * (D.map nC).sum = (D.map nC).sum * W := Nat.mul_comm _ _
      omega

theorem faceSubstsM_val {d : Nat} (Φ : FaceCtx d) :
    (faceSubstsM (m := Cost) d Φ).val = faceSubsts d Φ := by
  simp only [faceSubstsM, Cost.bind_val, cofNfListM_val, DimUnifier.idM_val, consistentSubstsM_val]
  show _ = Id.run (consistentSubstsM (Id.run (cofNfListM Φ)) (DimUnifier.id d) [])
  rw [cofNfListM_id]

/-- `faceSubsts` computes the normal form of each face once (`cofNfM_cost_le`), builds the
    identity unifier (`d + 1` steps), and searches (`consistentSubstsM_cost_le`). -/
theorem faceSubstsM_cost_le {d : Nat} (Φ : FaceCtx d) :
    (faceSubstsM (m := Cost) d Φ).cost ≤
      (Φ.map fun φ => φ.size * cofNfBound φ + 1).sum + d + 3 +
        (consistentPrefixes DSub.id [] (Φ.map cofNf)).length * searchWork d [] (Φ.map cofNf) := by
  have hΦ : (Φ.map fun φ => (cofNfM (m := Cost) φ).cost + 1).sum ≤
      (Φ.map fun φ => φ.size * cofNfBound φ + 1).sum := by
    have := sum_le_sum_add_mul (fun φ => (cofNfM (m := Cost) φ).cost + 1)
      (fun φ => φ.size * cofNfBound φ + 1) (fun _ => 0) 0 Φ
      (fun φ _ => by have := cofNfM_cost_le φ; omega)
    simpa using this
  have hs := consistentSubstsM_cost_le (Φ.map cofNf) (DimUnifier.id d) []
  rw [DimUnifier.toDSub_id] at hs
  simp only [faceSubstsM, Cost.bind_cost, Cost.tick_cost, cofNfListM_cost, DimUnifier.idM_cost,
    cofNfListM_val, DimUnifier.idM_val]
  omega

/-! ### The bound against the enumeration #152 replaced -/

/-- `choices` lists one branch per way of picking a clause from each face. -/
theorem choices_replicate_length {α : Type} (D : List (List α)) :
    ∀ k : Nat, (choices (List.replicate k D)).length = D.length ^ k
  | 0 => rfl
  | k + 1 => by
      simp [List.replicate_succ, choices, List.length_flatMap, choices_replicate_length D k,
        Nat.pow_succ, Nat.mul_comm, List.map_const']

private theorem copies_prefixes :
    (consistentPrefixes DSub.id []
      (List.replicate 12 [[((.var 0 : Dim 1), .zero)], [(.var 0, .one)]])).length = 25 := by
  decide

private theorem copies_searchWork :
    searchWork 1 [] (List.replicate 12 [[((.var 0 : Dim 1), .zero)], [(.var 0, .one)]]) = 12 := by
  decide

/-- Twelve copies of `i = 0 ∨ i = 1` in a face context over one variable, with an empty goal:
    the search visits `2 * 12 + 1 = 25` consistent prefixes, since below each face only the
    clause that agrees with the first choice is solvable, and spends at most `searchWork = 12`
    steps at each, so `entailsDfsM_cost_le` bounds it by `300` steps. `choices` lists
    `2 ^ 12 = 4,096` branches (`choices_replicate_length`), so an enumeration that takes a step
    per branch, as the one #152 replaced does, exceeds the bound. Seven copies are too few to show
    this: the bound is `15 * 12 = 180` steps against `128` branches; from eight copies on
    (`17 * 12 = 204` against `256`) the bound is below the branch count. -/
theorem consistentPrefixes_copies :
    let D : List (List (DimEqn 1)) := [[(.var 0, .zero)], [(.var 0, .one)]]
    let Ds := List.replicate 12 D
    (consistentPrefixes DSub.id [] Ds).length = 25 ∧ searchWork 1 [] Ds = 12 ∧
      (choices Ds).length = 4096 ∧
      (consistentPrefixes DSub.id [] Ds).length * searchWork 1 [] Ds < (choices Ds).length := by
  intro D Ds
  dsimp only [D, Ds]
  rw [copies_prefixes, copies_searchWork, choices_replicate_length]
  decide

/-- The same twelve copies of `i = 0 ∨ i = 1`, as conversion meets them: listing the unifiers of
    the solvable branches takes fewer steps than `choices` has branches, so a listing that takes a
    step per branch, as one that filters `choices` does, exceeds the bound. -/
theorem consistentSubstsM_copies :
    let D : List (List (DimEqn 1)) := [[(.var 0, .zero)], [(.var 0, .one)]]
    let Ds := List.replicate 12 D
    (consistentSubstsM (m := Cost) Ds (DimUnifier.id 1) []).cost ≤ 3650 ∧
      3650 < (choices Ds).length := by
  intro D Ds
  have h := consistentSubstsM_cost_le Ds (DimUnifier.id 1) []
  rw [DimUnifier.toDSub_id] at h
  obtain ⟨h1, h2, h3, _⟩ := consistentPrefixes_copies
  dsimp only [D, Ds] at h h1 h2 h3 ⊢
  rw [h1, h2] at h
  rw [h3]
  exact ⟨h, by decide⟩

end Feijoa.Rules
