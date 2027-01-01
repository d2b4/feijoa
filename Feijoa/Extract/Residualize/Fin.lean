import Feijoa.Extract.Residualize.Base

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! # The elements of `Fin n` as numbers

`Fin (succ n)` evaluates to `Sum (Fin n) Unit`. Its last element is `inr tt`, and the others are `inl` of the elements
of `Fin n`. A program holds the number `v` for the element that has `v` elements before it. So `inl` does not change
the number, and `inr tt` is the number `n`. -/

/-- `Fin n`, evaluated. -/
def finCl : Nat → Ty 0 0
  | 0 => .empty
  | n + 1 => .sum (finCl n) .unit

/-- The element of `Fin n` whose number is `v`. -/
def finVal : Nat → Nat → Tm 0 0
  | 0, _ => .tt
  | n + 1, v => if v = n then .inr .tt else .inl (finVal n v)

variable {S : Sig}

theorem finCl_wf : ∀ n, TyWf S [] .nil (finCl n)
  | 0 => .empty .nil
  | n + 1 => .sum (finCl_wf n) (.unit .nil)

theorem finVal_last (n : Nat) : finVal (n + 1) n = .inr .tt := by simp [finVal]

theorem finVal_inl {n v : Nat} (h : v < n) : finVal (n + 1) v = .inl (finVal n v) := by
  simp [finVal, Nat.ne_of_lt h]

theorem finVal_hasType : ∀ {n v : Nat}, v < n → HasType S [] .nil (finVal n v) (finCl n)
  | n + 1, v, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · rw [finVal_inl h]; exact .inl (finCl_wf n) (.unit .nil) (finVal_hasType h)
      · rw [finVal_last]; exact .inr (finCl_wf v) (.unit .nil) (.tt .nil)

theorem finTy_reifyNat (hSig : SigWf S) {L : Lvl × Lvl × Lvl} : ∀ {n : Nat},
    TyWf S [] (.nil : Ctx 0 0) (finTy L (reifyNat n)) → TyEq S [] .nil (finTy L (reifyNat n)) (finCl n)
  | 0, h => finTy_zero hSig h (.refl (.zero .nil))
  | n + 1, h => by
      obtain ⟨h1, h2⟩ := finTy_succ (j := reifyNat n) hSig h
      exact h2.trans (.sum (finTy_reifyNat hSig h1) (.refl (.unit .nil)))

/-- If `Empty` has no closed elements, one type is `Fin n` for only one `n`. -/
theorem finCl_inj (hSig : SigWf S) (hE : ∀ t : Tm 0 0, ¬ HasType S [] .nil t .empty) : ∀ {n m : Nat},
    TyEq S [] .nil (finCl n) (finCl m) → n = m
  | 0, 0, _ => rfl
  | _ + 1, 0, h => (hE _ (.conv (finVal_hasType (Nat.lt_succ_self _)) h)).elim
  | 0, _ + 1, h => (hE _ (.conv (finVal_hasType (Nat.lt_succ_self _)) h.sym)).elim
  | _ + 1, _ + 1, h => congrArg (· + 1) (finCl_inj hSig hE (h.sum_inj hSig).1)

end Feijoa.Extract
