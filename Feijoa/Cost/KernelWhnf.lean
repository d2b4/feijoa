import Feijoa.Cost.ExtractReduce
import Feijoa.Cost.Reducts
import Feijoa.Cost.TermEq
import Feijoa.Kernel.Eval.Run

/-!
# Step counts of the kernel reducer's helper sources (`Feijoa.Cost.KernelWhnf`, issue #327)

Production runs the kernel reducer `whnfTyM`/`whnfTmM` (`Feijoa/Kernel/Eval/Source.lean`) in `Id`.
Run in `Cost`, the helper sources it calls count their steps. Below, `w X` stands for
`X.size + X.cofSize`:
- `FaceCtx.dshiftFastM`: one step per face and one for the end, plus each face's `Cof` size;
- `Ctx.dshiftFastM`: one step per entry and one for the end, plus `w` of each entry
  (`Ctx.weight`);
- `Ctx.lookupFastM`: one step per entry walked past and one for the hit, plus the `shiftDTM`
  pass over the entry found, at most `x + 1 + Γ.weight`;
- `Ty.closedShiftFastM`: at most `w A`; `Ty.tsubst1FastM`/`Ty.tsubst2FastM`: the substitution
  pass; `Ty.dsubst1FastM`: exactly `w A`;
- `comPathPReductFastM`: one step plus the eight passes it runs;
- `lvlListLenEqM`: `min ls.length k + 1`;
- `tyDown0M`: one step, the substitution, the shift back and the comparison;
- `decodeIfF3TyM`: one step, plus the callback on an `El`/`Glue` head.

Each `_val` theorem shows the counted run returns production's value. `synthNeutralTyWithM` has a
`_val` theorem and no count, because its count is that of the callback it is given. The reducer
`whnfTyM`/`whnfTmM` itself has neither here; issue #327 records why.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it.
-/

namespace Feijoa.Syntax

/-- The total weight `w A` of a context's entries. -/
def Ctx.weight {d : Nat} : {n : Nat} → Ctx d n → Nat
  | 0, .nil => 0
  | _ + 1, .snoc Γ A => Γ.weight + (A.size + A.cofSize)

theorem FaceCtx.dshiftFastM_cost {d : Nat} : (Φ : FaceCtx d) →
    (FaceCtx.dshiftFastM (m := Cost) Φ).cost = Φ.length + 1 + (Φ.map Cof.size).sum
  | [] => rfl
  | a :: Φ => by
      simp only [FaceCtx.dshiftFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Cof.dshiftFastM_cost, FaceCtx.dshiftFastM_cost Φ, List.length_cons, List.map_cons,
        List.sum_cons]
      omega

theorem FaceCtx.dshiftFastM_val {d : Nat} : (Φ : FaceCtx d) →
    (FaceCtx.dshiftFastM (m := Cost) Φ).val = FaceCtx.dshiftFast Φ
  | [] => rfl
  | a :: Φ => by
      simp only [FaceCtx.dshiftFastM, FaceCtx.dshiftFast, Cost.bind_val, Cost.pure_val,
        Cof.dshiftFastM_val, FaceCtx.dshiftFastM_val Φ]

theorem Ctx.dshiftFastM_cost {d : Nat} : {n : Nat} → (Γ : Ctx d n) →
    (Ctx.dshiftFastM (m := Cost) Γ).cost = n + 1 + Γ.weight
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dshiftFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Ctx.dshiftFastM_cost Γ, Ty.dshiftFastM_cost, Ctx.weight]
      omega

theorem Ctx.dshiftFastM_val {d : Nat} : {n : Nat} → (Γ : Ctx d n) →
    (Ctx.dshiftFastM (m := Cost) Γ).val = Ctx.dshiftFast Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dshiftFastM, Ctx.dshiftFast, Cost.bind_val, Cost.pure_val,
        Ctx.dshiftFastM_val Γ, Ty.dshiftFastM_val]

theorem Ctx.lookupFastAuxM_cost_le {d n : Nat} : ∀ {j : Nat} (shift : Nat) (hm : j + shift = n)
    (Γ : Ctx d j) (k : Nat) (hk : k < j),
    (Ctx.lookupFastAuxM (m := Cost) shift hm Γ k hk).cost ≤ k + 1 + Γ.weight
  | _ + 1, _, _, .snoc _ A, 0, _ => by
      simp only [Ctx.lookupFastAuxM, Cost.bind_cost, Cost.tick_cost, Ty.shiftDTM_cost, Ctx.weight]
      omega
  | j + 1, shift, hm, .snoc Γ A, k + 1, hk => by
      have ih := Ctx.lookupFastAuxM_cost_le (shift + 1) (by omega : j + (shift + 1) = n) Γ k
        (Nat.lt_of_succ_lt_succ hk)
      simp only [Ctx.lookupFastAuxM, Cost.bind_cost, Cost.tick_cost, Ctx.weight]
      omega

theorem Ctx.lookupFastAuxM_val {d n : Nat} : ∀ {j : Nat} (shift : Nat) (hm : j + shift = n)
    (Γ : Ctx d j) (k : Nat) (hk : k < j),
    (Ctx.lookupFastAuxM (m := Cost) shift hm Γ k hk).val = Γ.lookupFastAux shift hm k hk
  | _ + 1, _, _, .snoc _ A, 0, _ => by
      simp only [Ctx.lookupFastAuxM, Ctx.lookupFastAux, Cost.bind_val, Ty.shiftDTM_val]
  | _ + 1, shift, hm, .snoc Γ _, k + 1, hk => by
      simp only [Ctx.lookupFastAuxM, Ctx.lookupFastAux, Cost.bind_val]
      exact Ctx.lookupFastAuxM_val (shift + 1) _ Γ k _

theorem Ctx.lookupFastM_cost_le {d n : Nat} (Γ : Ctx d n) (x : Fin n) :
    (Γ.lookupFastM (m := Cost) x).cost ≤ x.val + 1 + Γ.weight :=
  Ctx.lookupFastAuxM_cost_le 0 _ Γ x.val x.isLt

theorem Ctx.lookupFastM_val {d n : Nat} (Γ : Ctx d n) (x : Fin n) :
    (Γ.lookupFastM (m := Cost) x).val = Γ.lookupFast x :=
  Ctx.lookupFastAuxM_val 0 _ Γ x.val x.isLt

theorem Ty.closedShiftFastM_cost_le {d n : Nat} (A : Ty 0 0) :
    (A.closedShiftFastM (m := Cost) (d := d) (n := n)).cost ≤ A.size + A.cofSize := by
  cases d <;> cases n <;> simp [Ty.closedShiftFastM, Ty.shiftDTM_cost]

theorem Ty.closedShiftFastM_val {d n : Nat} (A : Ty 0 0) :
    (A.closedShiftFastM (m := Cost) (d := d) (n := n)).val = A.closedShiftFast := by
  rw [← Ty.closedShiftFastM_id]
  cases d <;> cases n <;> simp [Ty.closedShiftFastM, Ty.shiftDTM_val] <;> rfl

theorem Ty.tsubst1FastM_cost_le {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1FastM (m := Cost) u).cost ≤ A.size * (u.size + u.cofSize + 1) :=
  Ty.tsubstFastM_cost_le (.single u) A

theorem Ty.tsubst1FastM_val {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) :
    (A.tsubst1FastM (m := Cost) u).val = A.tsubst1Fast u :=
  Ty.tsubstFastM_val (.single u) A

theorem Ty.tsubst2FastM_cost_le {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2FastM (m := Cost) u1 u0).cost ≤
      A.size * ((u1.size + u1.cofSize) + (u0.size + u0.cofSize) + 1) :=
  Ty.tsubstFastM_cost_le (.pair2 u1 u0) A

theorem Ty.tsubst2FastM_val {d n : Nat} (A : Ty d (n + 2)) (u1 u0 : Tm d n) :
    (A.tsubst2FastM (m := Cost) u1 u0).val = A.tsubst2Fast u1 u0 :=
  Ty.tsubstFastM_val (.pair2 u1 u0) A

theorem Ty.dsubst1FastM_cost {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1FastM (m := Cost) r).cost = A.size + A.cofSize :=
  Ty.dsubstFastM_cost (.single r) A

theorem Ty.dsubst1FastM_val {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) :
    (A.dsubst1FastM (m := Cost) r).val = A.dsubst1Fast r :=
  Ty.dsubstFastM_val (.single r) A

theorem comPathPReductFastM_cost {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReductFastM (m := Cost) A a0 a1 r r' φ t b).cost =
      1 + φ.size + φ.dshiftFast.size + (t.size + t.cofSize) + (a0.size + a0.cofSize) +
        (a1.size + a1.cofSize) + (b.size + b.cofSize) + (A.size + A.cofSize) := by
  simp only [comPathPReductFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
    Cof.dshiftFastM_cost, Cof.dshiftFastM_val, Tm.dsubstFastM_cost, Tm.dshiftFastM_cost,
    Ty.dsubstFastM_cost]
  omega

theorem comPathPReductFastM_val {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPathPReductFastM (m := Cost) A a0 a1 r r' φ t b).val =
      comPathPReductFast A a0 a1 r r' φ t b := by
  simp only [comPathPReductFastM, Cost.bind_val, Cost.pure_val,
    Cof.dshiftFastM_val, Tm.dsubstFastM_val, Tm.dshiftFastM_val, Ty.dsubstFastM_val]
  rfl

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

theorem lvlListLenEqM_val : (ls : List Lvl) → (k : Nat) →
    (lvlListLenEqM (m := Cost) ls k).val = decide (ls.length = k)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => by
      simp only [lvlListLenEqM, Cost.bind_val, List.length_cons, Nat.add_right_cancel_iff]
      exact lvlListLenEqM_val rest k

theorem lvlListLenEqM_cost : (ls : List Lvl) → (k : Nat) →
    (lvlListLenEqM (m := Cost) ls k).cost = min ls.length k + 1
  | [], 0 => rfl
  | [], _ + 1 => by simp [lvlListLenEqM]
  | _ :: _, 0 => by simp [lvlListLenEqM]
  | _ :: rest, k + 1 => by
      simp only [lvlListLenEqM, Cost.bind_cost, Cost.tick_cost, List.length_cons,
        lvlListLenEqM_cost rest k]
      omega

theorem tyDown0M_val {d n : Nat} (A : Ty (d + 1) n) : (tyDown0M (m := Cost) A).val = tyDown0 A := by
  rw [← tyDown0M_id]
  simp only [tyDown0M, Cost.bind_val, Ty.dsubst1FastM_val, Ty.dshiftFastM_val,
    Ty.beqM_val, Id.run_bind, Ty.dsubst1FastM_id, Ty.dshiftFastM_id, Ty.beqM_id]
  split <;> rfl

theorem tyDown0M_cost_le {d n : Nat} (A : Ty (d + 1) n) :
    (tyDown0M (m := Cost) A).cost ≤
      1 + (A.size + A.cofSize) + ((A.dsubst1Fast .zero).size + (A.dsubst1Fast .zero).cofSize) +
        ((A.dsubst1Fast .zero).dshiftFast.size + (A.dsubst1Fast .zero).dshiftFast.cofSize +
          (A.dsubst1Fast .zero).dshiftFast.lvlSize) := by
  simp only [tyDown0M, Cost.bind_cost, Cost.tick_cost, Ty.dsubst1FastM_cost,
    Ty.dsubst1FastM_val, Ty.dshiftFastM_cost, Ty.dshiftFastM_val]
  have h := Ty.beqM_cost_le ((A.dsubst1Fast .zero).dshiftFast) A
  split <;> simp only [Cost.pure_cost] <;> omega

theorem decodeIfF3TyM_val {d n : Nat} {wM : Ty d n → Cost (CheckOutcome (Ty d n))}
    {w : Ty d n → CheckOutcome (Ty d n)} (hw : ∀ A, (wM A).val = w A) (A : Ty d n) :
    (decodeIfF3TyM wM A).val = decodeIfF3Ty w A := by
  cases A <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyUnOp›) <;> (try cases ‹BinderKind›) <;>
    simp only [decodeIfF3TyM, decodeIfF3Ty, Cost.bind_val, hw] <;> rfl

theorem decodeIfF3TyM_cost_le {d n : Nat} {wM : Ty d n → Cost (CheckOutcome (Ty d n))}
    {W : Nat} (hw : ∀ A, (wM A).cost ≤ W) (A : Ty d n) :
    (decodeIfF3TyM wM A).cost ≤ W + 1 := by
  cases A <;> (try cases ‹TyLeaf›) <;> (try cases ‹TyUnOp›) <;> (try cases ‹BinderKind›) <;>
    simp only [decodeIfF3TyM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost] <;>
    first | omega | (rw [Nat.add_comm]; exact Nat.add_le_add_right (hw _) 1)

theorem CheckOutcome.bindM_val {α β : Type} (x : Cost (CheckOutcome α))
    (f : α → Cost (CheckOutcome β)) :
    (CheckOutcome.bindM x f).val = x.val.bind (fun a => (f a).val) := by
  simp only [CheckOutcome.bindM, Cost.bind_val]
  cases x.val <;> rfl

theorem synthNeutralTyWithM_val {d n : Nat} (t : Tm d n) :
    ∀ {wM : Ty d n → Cost (CheckOutcome (Ty d n))} {w : Ty d n → CheckOutcome (Ty d n)},
      (∀ A, (wM A).val = w A) → ∀ (S : Sig) (Γ : Ctx d n),
      (synthNeutralTyWithM wM S Γ t).val = synthNeutralTyWith w S Γ t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro wM w hw S Γ
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
         (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [synthNeutralTyWithM, synthNeutralTyWith, Cost.bind_val,
         Cost.pure_val, CheckOutcome.bindM_val, Ctx.lookupFastM_val, Sig.lookupM_val,
         Ty.tsubst1FastM_val, Ty.dsubst1FastM_val,
         Option.bind] <;>
       repeat' (first | rfl | split | simp_all [decodeIfF3TyM_val hw, lvlListLenEqM_val,
         Ty.lsubstM_val, Ty.closedShiftFastM_val, CheckOutcome.bind,
         CheckOutcome.bindM_val, Cost.bind_val, Cost.pure_val, Ty.tsubst1FastM_val,
         Ty.tsubst2FastM_val, Ty.dsubst1FastM_val, Tm.dsubst1FastM_val]))

end Feijoa.Kernel
