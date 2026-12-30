import Feijoa.Model
import Feijoa.Extract

/-! What the proof of docs/design/finite-types-in-programs.md needs about the types `Fin n`: a type cannot be both
`Fin n` and `Fin m` for two numbers, and `Fin 0` has no elements. Both follow from consistency and the
injectivity rule for `Sum`, with no axioms beyond `propext` and `Quot.sound`. -/

open Feijoa Feijoa.Syntax Feijoa.Rules Feijoa.Extract

/-- `Fin i`, as the extractor would recognize it. -/
def finTy {d n : Nat} (i : Tm d n) : Ty d n :=
  .el (.natRec (.u .zero) (.cEmpty .zero) (.cSum (.var 0) (.cUnit .zero)) i)

variable {S : Sig}

theorem reify_nat : ∀ n, HasType S [] .nil (reifyNat n) .nat
  | 0 => .zero .nil
  | n + 1 => .succ (reify_nat n)

theorem motive : TyWf S [] (.snoc (.nil : Ctx 0 0) .nat) (.u .zero : Ty 0 1) := .u _ (.snoc .nil (.nat .nil))

theorem base : HasType S [] .nil (.cEmpty .zero) ((.u .zero : Ty 0 1).tsubst1 .zero) := .cEmpty _ .nil

theorem stepTy : HasType S [] (.snoc (.snoc (.nil : Ctx 0 0) .nat) (.u .zero)) (.cSum (.var 0) (.cUnit .zero))
    ((.u .zero : Ty 0 1).tsubst TSub.natStep) := by
  have w : CtxWf S [] (.snoc (.snoc .nil .nat) (.u .zero) : Ctx 0 2) := .snoc (.snoc .nil (.nat .nil)) motive
  exact .conv (.cSum (.var w 0) (.cUnit .zero w)) (.u_cong w (by intro ρ; simp [Lvl.eval]))

theorem code (n : Nat) : HasType S [] .nil
    (.natRec (.u .zero) (.cEmpty .zero) (.cSum (.var 0) (.cUnit .zero)) (reifyNat n)) (.u .zero) :=
  .natRec motive base stepTy (reify_nat n)

theorem fin_zero : TyEq S [] .nil (finTy (reifyNat 0)) .empty :=
  .trans (.el_cong (.natRec_zero motive base stepTy)) (.el_cEmpty _ .nil)

theorem fin_succ (n : Nat) : TyEq S [] .nil (finTy (reifyNat (n + 1))) (.sum (finTy (reifyNat n)) .unit) :=
  .trans (.el_cong (.natRec_succ motive base stepTy (reify_nat n)))
    (.trans (.el_cSum (code n) (.cUnit .zero .nil)) (.sum (.refl (.el (code n))) (.el_cUnit _ .nil)))

theorem fin_wf (n : Nat) : TyWf S [] .nil (finTy (reifyNat n)) := .el (code n)

/-- `Fin 0` has no elements. -/
theorem no_element (hA : AssumptionFree S) (hS : SigWf S) (t : Tm 0 0) : ¬ HasType S [] .nil t (finTy (reifyNat 0)) :=
  fun h => Feijoa.Model.consistency hA hS t (.conv h fin_zero)

theorem not_succ (hA : AssumptionFree S) (hS : SigWf S) (n : Nat) :
    ¬ TyEq S [] .nil (finTy (reifyNat (n + 1))) (finTy (reifyNat 0)) := fun h =>
  no_element hA hS (.inr .tt)
    (.conv (.inr (fin_wf n) (.unit .nil) (.tt .nil)) (.trans (.sym (fin_succ n)) h))

/-- One type is `Fin n` for only one number `n`. -/
theorem index_unique (hA : AssumptionFree S) (hS : SigWf S) : ∀ n m,
    TyEq S [] .nil (finTy (reifyNat n)) (finTy (reifyNat m)) → n = m
  | 0, 0, _ => rfl
  | n + 1, 0, h => (not_succ hA hS n h).elim
  | 0, m + 1, h => (not_succ hA hS m (.sym h)).elim
  | n + 1, m + 1, h => congrArg (· + 1)
      (index_unique hA hS n m (.sum_inj_l (.trans (.sym (fin_succ n)) (.trans h (fin_succ m)))))

#print axioms no_element
#print axioms index_unique
