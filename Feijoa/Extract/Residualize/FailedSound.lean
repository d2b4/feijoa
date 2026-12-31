import Feijoa.Extract.Residualize.LowerDefs

/-!
# A term that failed is found again (`Feijoa.Extract.Residualize.FailedSound`)

The extractor remembers the terms that it could not translate (`Failed`), and does not try a term that has the
same `Problem` as one of them. To be fast, `Failed.why?` compares two numbers before it compares the `Problem`s:
`shapeDigit` and `problemKey`. Here is the proof that these never hide a term:

- `Failed.why?_inTerm`: after a term failed, every term with the same `Problem` is found;
- `Failed.why?_inTerm_of_isSome`: a term that is found is still found after another one failed.

What `why?` answers cannot make a wrong program: it can only stop an attempt.
-/

namespace Feijoa.Syntax
open Feijoa

/-! ## The two numbers are the same for equal `Problem`s -/

theorem hash_var_renumber {ρ : Nat → Nat} {r : Nat} (hρ : ∀ x, ρ x ≤ r) (k m x : Nat) (hm : k + r ≤ m) :
    Extract.hash.var k (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k))).val = Extract.hash.var k x := by
  have := hρ (x - k)
  simp only [Extract.hash, Fin.ofNat]
  by_cases h : x < k
  · simp only [h, ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]; simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [Nat.mod_eq_of_lt (by omega)]; simp only [show ¬ k + ρ (x - k) < k by omega, ite_false]

local macro "fold_renumber" hF:ident r:ident : tactic => `(tactic| (
  intros; rename_i k m h
  have h1 : k + 1 + $r ≤ m + 1 := by omega
  have h2 : k + 2 + $r ≤ m + 2 := by omega
  have h3 : k + 3 + $r ≤ m + 3 := by omega
  try simp only [Ty.renumber, Tm.renumber, Ty.fold, Tm.fold]
  first
    | done
    | exact $hF _ _ _ h
    | rfl
    | (simp only [h, h1, h2, h3, *]; done)
    | (cases ‹TmLeaf› <;> rfl)))

theorem Ty.fold_renumber {F : Extract.Fold} {ρ : Nat → Nat} {r : Nat}
    (hF : ∀ k m x : Nat, k + r ≤ m →
      F.var k (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k))).val = F.var k x)
    {d n : Nat} (a : Ty d n) :
    ∀ k m : Nat, k + r ≤ m → (a.renumber ρ k (m := m)).fold F k = a.fold F k := by
  induction a using Ty.rec (motive_2 := fun {d n} b =>
    ∀ k m : Nat, k + r ≤ m → (b.renumber ρ k (m := m)).fold F k = b.fold F k) <;> fold_renumber hF r

theorem Tm.fold_renumber {F : Extract.Fold} {ρ : Nat → Nat} {r : Nat}
    (hF : ∀ k m x : Nat, k + r ≤ m →
      F.var k (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k))).val = F.var k x)
    {d n : Nat} (a : Tm d n) :
    ∀ k m : Nat, k + r ≤ m → (a.renumber ρ k (m := m)).fold F k = a.fold F k := by
  induction a using Tm.rec (motive_1 := fun {d n} b =>
    ∀ k m : Nat, k + r ≤ m → (b.renumber ρ k (m := m)).fold F k = b.fold F k) <;> fold_renumber hF r

theorem Tm.shape_renumber (ρ : Nat → Nat) (j : Nat) : ∀ {d n : Nat} (t : Tm d n) (k m : Nat),
    (t.renumber ρ k (m := m)).shape j = t.shape j := by
  have hc : ∀ {d n : Nat} (t : Tm d n) (k m : Nat), (t.renumber ρ k (m := m)).ctorIdx = t.ctorIdx := by
    intro d n t k m; cases t <;> simp only [Tm.renumber] <;> rfl
  induction j with
  | zero => intro d n t k m; cases t <;> first | rfl | exact hc _ k m
  | succ j ih =>
      intro d n t k m
      cases t
      case binOp op a b =>
        cases op
        case app => simp only [Tm.renumber, Tm.shape, hc, ih]
        all_goals rfl
      all_goals
        simp only [Tm.renumber, Tm.shape, ih]
        try rfl
end Feijoa.Syntax

namespace Feijoa.Extract
open Feijoa.Syntax

theorem placeIn_le {n : Nat} (x : Nat) (l : List (Fin n)) : placeIn x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih => unfold placeIn; split <;> simp only [List.length] <;> omega

theorem problemKey_problem {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (e : Option (Expected n)) :
    problemKey (problem Γ t e).t (problem Γ t e).expected = problemKey t e := by
  have hF := hash_var_renumber fun x => placeIn_le x (usedVars Γ t e)
  have h0 := Nat.le_of_eq (Nat.zero_add (usedVars Γ t e).length)
  simp only [problemKey, problem, Tm.fold_renumber (ρ := fun x => placeIn x (usedVars Γ t e)) hF t 0 _ h0]
  cases e with
  | none => simp only [Option.map]
  | some E =>
      simp only [Option.map, Expected.renumber, Ty.fold_renumber (ρ := fun x => placeIn x (usedVars Γ t (some E))) hF E.ty 0 _ h0]

theorem shapeDigit_problem {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (e : Option (Expected n)) :
    shapeDigit (problem Γ t e).t (problem Γ t e).expected = shapeDigit t e := by
  cases e <;> simp only [shapeDigit, problem, Tm.shape_renumber] <;> rfl

/-! ## The tree -/

theorem FailedTerms.find?_add_self {p : FailedTerm → Bool} {f : FailedTerm} (hf : p f = true) (t : FailedTerms) :
    ∀ k, ((t.add f k).find? p k).isSome = true := by
  induction t with
  | none => intro k; simp only [add, find?, hf, ite_true, Option.isSome]
  | node g a b iha ihb =>
      intro k
      by_cases hk : k % 2 = 0 <;> by_cases hg : p g = true <;>
        simp only [add, find?, hk, hg, ite_true, ite_false, iha, ihb, Option.isSome_some, Bool.false_eq_true]

theorem FailedTerms.find?_add {p : FailedTerm → Bool} (f : FailedTerm) (t : FailedTerms) :
    ∀ j k, (t.find? p k).isSome = true → ((t.add f j).find? p k).isSome = true := by
  induction t with
  | none => intro j k h; cases h
  | node g a b iha ihb =>
      intro j k h
      by_cases hg : p g = true
      · unfold add; split <;> simp only [find?, hg, ite_true, Option.isSome_some]
      · by_cases hk : k % 2 = 0 <;> simp only [find?, hk, hg, ite_true, ite_false, Bool.false_eq_true] at h <;>
          unfold add <;> split <;>
          simp only [find?, hk, hg, ite_true, ite_false, Bool.false_eq_true, h, iha _ _, ihb _ _]
/-! ## Looking up a term that failed -/

theorem ExtractErr.failed_inTerm (tr : Trail) (err : ExtractErr) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n)
    (e : Option (Expected n)) : (err.inTerm tr Γ t e).failed tr =
      { err.failed tr with
        terms := (err.failed tr).terms.add ⟨n, Γ, t, e, err.reason, problemKey t e⟩ (problemKey t e)
        shapes := (err.failed tr).shapes ||| 1 <<< shapeDigit t e } := rfl

/-- After a term failed, every term with the same `Problem` is found. -/
theorem Failed.why?_inTerm (tr : Trail) (err : ExtractErr) {n m : Nat} (Γ : Ctx 0 n) (t : Tm 0 n)
    (e : Option (Expected n)) (Δ : Ctx 0 m) (u : Tm 0 m) (e' : Option (Expected m)) (h : problem Γ t e = problem Δ u e') :
    (((err.inTerm tr Γ t e).failed tr).why? Δ u e').isSome = true := by
  have hd : (1 <<< shapeDigit u e').testBit (shapeDigit u e') = true := by
    rw [Nat.testBit, Nat.shiftLeft_shiftRight]; rfl
  have hk : problemKey t e = problemKey u e' := by
    rw [← problemKey_problem Γ t e, h, problemKey_problem]
  have hs : shapeDigit t e = shapeDigit u e' := by
    rw [← shapeDigit_problem Γ t e, h, shapeDigit_problem]
  simp only [why?, ExtractErr.failed_inTerm, hs, hk, Nat.testBit_or, hd, Bool.or_true,
    Bool.not_true, Bool.false_eq_true, ite_false, Option.isSome_map]
  exact FailedTerms.find?_add_self
    ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (rfl : problemKey u e' = _), decide_eq_true h⟩) _ _

/-- A term that is found is still found after another one failed. -/
theorem Failed.why?_inTerm_of_isSome (tr : Trail) (err : ExtractErr) {n m : Nat} (Γ : Ctx 0 n) (t : Tm 0 n)
    (e : Option (Expected n)) (Δ : Ctx 0 m) (u : Tm 0 m) (e' : Option (Expected m))
    (h : ((err.failed tr).why? Δ u e').isSome = true) :
    (((err.inTerm tr Γ t e).failed tr).why? Δ u e').isSome = true := by
  unfold why? at h
  split at h
  · cases h
  next hb =>
    rw [Option.isSome_map] at h
    have hb : (err.failed tr).shapes.testBit (shapeDigit u e') = true := by
      cases hc : (err.failed tr).shapes.testBit (shapeDigit u e') with
      | true => rfl
      | false => exact absurd (by rw [hc]; rfl) hb
    simp only [why?, ExtractErr.failed_inTerm, Nat.testBit_or, hb, Bool.true_or, Bool.not_true,
      Bool.false_eq_true, ite_false, Option.isSome_map]
    exact FailedTerms.find?_add _ _ _ _ h

end Feijoa.Extract
