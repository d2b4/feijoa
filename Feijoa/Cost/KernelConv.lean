import Feijoa.Cost.KernelWhnf
import Feijoa.Cost.CofDec
import Feijoa.Kernel.Conv.Run

/-!
# Step counts of conversion's helper sources (`Feijoa.Cost.KernelConv`, issue #340)

Production runs conversion `convTyWithM`/`convTmWithM`/`convNeutWithM`
(`Feijoa/Kernel/Conv/Source.lean`) in `Id`. Run in `Cost`, the helper sources of
`Feijoa/Kernel/Conv/Helpers.lean` count their steps. Below, `w X` stands for `X.size + X.cofSize`
and `N l` for `Lvl.nodes l`, the number of nodes of a level:
- `Lvl.varsSuccM`, `Lvl.floorVarsM`: one step per entry and one for the end;
- `Lvl.nfM`: at most `N l * N l + N l`, since the normal form of a level has at most `N l`
  variable entries and each `succ` passes over them once;
- `Lvl.leDecM`: one step, the two normal forms, the floor, and the variable check, at most
  `(N a + 1) * (N b + 2)` steps for the last;
- `Lvl.eqDecM`, `Lvl.listEqDecM`: the `leDecM` calls they make, plus one step each;
- `Ctx.dsubstFastM`: one step per entry and one for the end, plus `w` of each entry
  (`Ctx.weight`); `Ty.listMotiveFastM`: exactly `w A`; `Tm.reflIdFastM`: `1 + w a`;
- `truncSqTyFastM`, `quotEqTyFastM`, `quotSetTyFastM`: one step and their shifts and
  substitutions, each substitution bounded by `Ty.tsubstFastM_cost_le`;
- `hasLitArgM`, `peelSuccM`: at most one step per node, `t.size`;
- `unfoldConstHeadOnceM`: one step per spine node, then the lookup, the level check and the
  instantiation of the body.

Each `_val` theorem shows the counted run returns production's value, given, for a source that
takes a callback, that the callback's counted run returns the definition's. The helpers that call
the kernel reducer (`litHeadM`, `litStepM`, `litAllM`, `evalNatLitM`, `inferCodeLvlExactStepM`,
`inferCodeLvlExactM`, `inferCodeLvlM`) have neither: their value needs that of `whnfTmM` run in
`Cost`, which issue #327 left unproved, and their count is that of the reducer, which has no
useful closed form (`docs/research-log/2026-12-17-kernel-whnf-counted-sources.md`).

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it.
-/

namespace Feijoa.Syntax

open Feijoa.Rules

/-! ## Levels -/

/-- The number of nodes of a level. -/
def Lvl.nodes : Lvl → Nat
  | .zero => 1
  | .succ l => l.nodes + 1
  | .lmax a b => a.nodes + b.nodes + 1
  | .lvar _ => 1

theorem Lvl.nf_length_le : (l : Lvl) → l.nf.2.length ≤ l.nodes
  | .zero => by simp [Lvl.nf, Lvl.nodes]
  | .succ l => by
      have := Lvl.nf_length_le l
      simp only [Lvl.nf, List.length_map, Lvl.nodes]; omega
  | .lmax a b => by
      have := Lvl.nf_length_le a
      have := Lvl.nf_length_le b
      simp only [Lvl.nf, List.length_append, Lvl.nodes]; omega
  | .lvar _ => by simp [Lvl.nf, Lvl.nodes]

theorem Lvl.varsSuccM_cost : (vs : List (Nat × Nat)) →
    (Lvl.varsSuccM (m := Cost) vs).cost = vs.length + 1
  | [] => rfl
  | ik :: rest => by
      simp only [Lvl.varsSuccM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Lvl.varsSuccM_cost rest, List.length_cons]
      omega

theorem Lvl.varsSuccM_val : (vs : List (Nat × Nat)) →
    (Lvl.varsSuccM (m := Cost) vs).val = vs.map fun ik => (ik.1, ik.2 + 1)
  | [] => rfl
  | ik :: rest => by
      simp only [Lvl.varsSuccM, Cost.bind_val, Cost.pure_val, Lvl.varsSuccM_val rest,
        List.map_cons]

theorem Lvl.floorVarsM_cost : (vs : List (Nat × Nat)) →
    (Lvl.floorVarsM (m := Cost) vs).cost = vs.length + 1
  | [] => rfl
  | ik :: rest => by
      simp only [Lvl.floorVarsM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Lvl.floorVarsM_cost rest, List.length_cons]
      omega

theorem Lvl.floorVarsM_val : (vs : List (Nat × Nat)) →
    (Lvl.floorVarsM (m := Cost) vs).val = Lvl.floorVars vs
  | [] => rfl
  | (_, k) :: rest => by
      simp only [Lvl.floorVarsM, Lvl.floorVars, Cost.bind_val, Cost.pure_val,
        Lvl.floorVarsM_val rest, Lvl.natMax_eq]

theorem Lvl.nfM_val : (l : Lvl) → (Lvl.nfM (m := Cost) l).val = l.nf
  | .zero => rfl
  | .succ l => by
      simp only [Lvl.nfM, Lvl.nf, Cost.bind_val, Cost.pure_val, Lvl.nfM_val l, Lvl.varsSuccM_val]
  | .lmax a b => by
      simp only [Lvl.nfM, Lvl.nf, Cost.bind_val, Cost.pure_val, Lvl.nfM_val a, Lvl.nfM_val b,
        listAppendM_val, Lvl.natMax_eq]
  | .lvar _ => rfl

theorem Lvl.nfM_cost_le : (l : Lvl) → (Lvl.nfM (m := Cost) l).cost ≤ l.nodes * l.nodes + l.nodes
  | .zero => by simp [Lvl.nfM, Lvl.nodes]
  | .succ l => by
      have ih := Lvl.nfM_cost_le l
      have hv := Lvl.nf_length_le l
      simp only [Lvl.nfM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Lvl.nfM_val, Lvl.varsSuccM_cost, Lvl.nodes]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
      omega
  | .lmax a b => by
      have iha := Lvl.nfM_cost_le a
      have ihb := Lvl.nfM_cost_le b
      have hva := Lvl.nf_length_le a
      simp only [Lvl.nfM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Lvl.nfM_val, listAppendM_cost, Lvl.nodes]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
      omega
  | .lvar _ => by simp [Lvl.nfM, Lvl.nodes]

theorem Lvl.leDecM_val (a b : Lvl) : (Lvl.leDecM (m := Cost) a b).val = Lvl.leDec a b := by
  simp only [Lvl.leDecM, Lvl.leDec, Cost.bind_val, Lvl.nfM_val, Lvl.floorVarsM_val, Lvl.natMax_eq]
  split
  · next h =>
      rw [listAllM_val, Nat.ble_eq_true_of_le h, Bool.true_and]
      simp only [listAnyM_val, Cost.pure_val]
      exact Lvl.leDec_vars_eq _ _
  · next h =>
      cases hb : Nat.ble a.nf.1 (max b.nf.1 (Lvl.floorVars b.nf.2))
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem Lvl.leDecM_cost_le (a b : Lvl) :
    (Lvl.leDecM (m := Cost) a b).cost ≤
      (a.nodes * a.nodes + a.nodes) + (b.nodes * b.nodes + b.nodes) + b.nodes +
        (a.nodes + 1) * (b.nodes + 2) + 2 := by
  have ha := Lvl.nfM_cost_le a
  have hb := Lvl.nfM_cost_le b
  have hla := Lvl.nf_length_le a
  have hlb := Lvl.nf_length_le b
  simp only [Lvl.leDecM, Cost.bind_cost, Cost.tick_cost, Lvl.nfM_val,
    Lvl.floorVarsM_cost]
  split
  · have hall := listAllM_cost_le (fun ik => listAnyM (m := Cost)
        (fun jm => pure (Lvl.varLe ik jm)) b.nf.2) a.nf.2
    have hany' : ∀ ik (xs : List (Nat × Nat)),
        (listAnyM (m := Cost) (fun jm => pure (Lvl.varLe ik jm)) xs).cost ≤ xs.length + 1 := by
      intro ik xs
      induction xs with
      | nil => simp [listAnyM]
      | cons x xs ih =>
          simp only [listAnyM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Cost.pure_val,
            List.length_cons]
          split <;> (try simp only [Cost.pure_cost]) <;> omega
    have hany : ∀ ik, (listAnyM (m := Cost) (fun jm => pure (Lvl.varLe ik jm)) b.nf.2).cost ≤
        b.nf.2.length + 1 := fun ik => hany' ik b.nf.2
    have hsum : (a.nf.2.map fun ik =>
        (listAnyM (m := Cost) (fun jm => pure (Lvl.varLe ik jm)) b.nf.2).cost + 1).sum ≤
        a.nf.2.length * (b.nf.2.length + 2) := by
      have : ∀ (xs : List (Nat × Nat)), (xs.map fun ik =>
          (listAnyM (m := Cost) (fun jm => pure (Lvl.varLe ik jm)) b.nf.2).cost + 1).sum ≤
          xs.length * (b.nf.2.length + 2) := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have := hany x
            omega
      exact this a.nf.2
    have hm : a.nf.2.length * (b.nf.2.length + 2) ≤ a.nodes * (b.nodes + 2) :=
      Nat.mul_le_mul hla (by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at *
    omega
  · simp only [Cost.pure_cost]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at *
    omega

/-- The bound of `Lvl.leDecM_cost_le` for `a` and `b`. -/
def Lvl.leDecBound (a b : Lvl) : Nat :=
  (a.nodes * a.nodes + a.nodes) + (b.nodes * b.nodes + b.nodes) + b.nodes +
    (a.nodes + 1) * (b.nodes + 2) + 2

theorem Lvl.eqDecM_val (a b : Lvl) : (Lvl.eqDecM (m := Cost) a b).val = Lvl.eqDec a b := by
  simp only [Lvl.eqDecM, Lvl.eqDec, Cost.bind_val, Lvl.leDecM_val]
  cases Lvl.leDec a b <;> simp [Lvl.leDecM_val]

theorem Lvl.eqDecM_cost_le (a b : Lvl) :
    (Lvl.eqDecM (m := Cost) a b).cost ≤ 1 + Lvl.leDecBound a b + Lvl.leDecBound b a := by
  have h1 := Lvl.leDecM_cost_le a b
  have h2 := Lvl.leDecM_cost_le b a
  simp only [Lvl.leDecBound] at *
  simp only [Lvl.eqDecM, Cost.bind_cost, Cost.tick_cost]
  split <;> (try simp only [Cost.pure_cost]) <;> omega

/-- The bound of `Lvl.listEqDecM_cost_le`: one step per pair and one for the end, plus both
    `leDecM` bounds of each pair. -/
def Lvl.listEqDecBound : List Lvl → List Lvl → Nat
  | a :: as, b :: bs => 2 + Lvl.leDecBound a b + Lvl.leDecBound b a + Lvl.listEqDecBound as bs
  | _, _ => 1

theorem Lvl.listEqDecM_val : (us vs : List Lvl) →
    (Lvl.listEqDecM (m := Cost) us vs).val = Lvl.listEqDec us vs
  | [], [] => rfl
  | a :: as, b :: bs => by
      simp only [Lvl.listEqDecM, Lvl.listEqDec, Cost.bind_val, Lvl.eqDecM_val]
      cases Lvl.eqDec a b <;> simp [Lvl.listEqDecM_val as bs]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem Lvl.listEqDecM_cost_le : (us vs : List Lvl) →
    (Lvl.listEqDecM (m := Cost) us vs).cost ≤ Lvl.listEqDecBound us vs
  | [], [] => by simp [Lvl.listEqDecM, Lvl.listEqDecBound]
  | a :: as, b :: bs => by
      have h1 := Lvl.eqDecM_cost_le a b
      have h2 := Lvl.listEqDecM_cost_le as bs
      simp only [Lvl.listEqDecM, Cost.bind_cost, Cost.tick_cost, Lvl.listEqDecBound]
      split <;> (try simp only [Cost.pure_cost]) <;> omega
  | [], _ :: _ => by simp [Lvl.listEqDecM, Lvl.listEqDecBound]
  | _ :: _, [] => by simp [Lvl.listEqDecM, Lvl.listEqDecBound]

/-! ## Contexts and premise types -/

theorem Ctx.dsubstFastM_cost {k d : Nat} (s : FastDSub k d) : {n : Nat} → (Γ : Ctx d n) →
    (Ctx.dsubstFastM (m := Cost) s Γ).cost = n + 1 + Γ.weight
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dsubstFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
        Ctx.dsubstFastM_cost s Γ, Ty.dsubstFastM_cost, Ctx.weight]
      omega

theorem Ctx.dsubstFastM_val {k d : Nat} (s : FastDSub k d) : {n : Nat} → (Γ : Ctx d n) →
    (Ctx.dsubstFastM (m := Cost) s Γ).val = Γ.dsubstFast s
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
      simp only [Ctx.dsubstFastM, Ctx.dsubstFast, Cost.bind_val, Cost.pure_val,
        Ctx.dsubstFastM_val s Γ, Ty.dsubstFastM_val]

theorem Ty.listMotiveFastM_cost {d n : Nat} (A : Ty d (n + 1)) :
    (A.listMotiveFastM (m := Cost)).cost = A.size + A.cofSize := Ty.shiftDTM_cost _ _ _ _ _ _ A

theorem Ty.listMotiveFastM_val {d n : Nat} (A : Ty d (n + 1)) :
    (A.listMotiveFastM (m := Cost)).val = A.listMotiveFast := Ty.shiftDTM_val _ _ _ _ _ _ A

theorem Tm.reflIdFastM_cost {d n : Nat} (a : Tm d n) :
    (a.reflIdFastM (m := Cost)).cost = 1 + (a.size + a.cofSize) := by
  simp only [Tm.reflIdFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Tm.dshiftFastM_cost]
  omega

theorem Tm.reflIdFastM_val {d n : Nat} (a : Tm d n) :
    (a.reflIdFastM (m := Cost)).val = a.reflIdFast := by
  simp only [Tm.reflIdFastM, Tm.reflIdFast, Cost.bind_val, Cost.pure_val, Tm.dshiftFastM_val]

theorem truncSqTyFastM_val {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTyFastM (m := Cost) A C).val = truncSqTyFast A C := by
  simp only [truncSqTyFastM, truncSqTyFast, Cost.bind_val, Cost.pure_val, Ty.tshiftFastM_val,
    Ty.dshiftFastM_val, Ty.tsubstFastM_val, Ty.shiftDTM_val]

theorem quotEqTyFastM_val {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) : (quotEqTyFastM (m := Cost) A R C f).val = quotEqTyFast A R C f := by
  simp only [quotEqTyFastM, quotEqTyFast, Cost.bind_val, Cost.pure_val, Ty.tshiftFastM_val,
    Ty.dshiftFastM_val, Ty.tsubstFastM_val, Tm.tsubstFastM_val]

theorem quotSetTyFastM_val {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTyFastM (m := Cost) A R C).val = quotSetTyFast A R C := by
  simp only [quotSetTyFastM, quotSetTyFast, Cost.bind_val, Cost.pure_val, Ty.tshiftFastM_val,
    Ty.dshiftFastM_val, Ty.tsubstFastM_val, Ty.shiftDTM_val]

/-- One step, four shifts of `C` and one of `A`, and the substitution of a three-node `squash`
    into `C`, which `Ty.tsubstFastM_cost_le` bounds by `4 * C.size`. -/
theorem truncSqTyFastM_cost_le {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) :
    (truncSqTyFastM (m := Cost) A C).cost ≤
      1 + (A.size + A.cofSize) + 4 * (C.size + C.cofSize) + 4 * C.size := by
  have h := Ty.tsubstFastM_cost_le (.head 3 (.squash (.var 3) (.var 2) (.var 0)))
    (C.dshiftFastM (m := Cost)).val
  simp only [FastTSub.weight, Tm.size, Tm.cofSize, Ty.dshiftFastM_val, Ty.dshiftFast_size] at h
  simp only [truncSqTyFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Ty.tshiftFastM_cost,
    Ty.dshiftFastM_cost, Ty.shiftDTM_cost, Ty.shiftDTM_val, Ty.shiftDT_size_eq,
    Ty.shiftDT_cofSize_eq, Ty.dshiftFastM_val]
  omega

/-- One step, a shift of `A` and of `C`, the substitution of a four-node `quotEq` into `C`, and
    two substitutions of a variable into `f`. -/
theorem quotEqTyFastM_cost_le {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) : (quotEqTyFastM (m := Cost) A R C f).cost ≤
      1 + (A.size + A.cofSize) + (C.size + C.cofSize) + 5 * C.size + 4 * f.size := by
  have h1 := Ty.tsubstFastM_cost_le (.head 2 (.quotEq (.var 2) (.var 1) (.var 0) (.var 0)))
    (C.dshiftFastM (m := Cost)).val
  have h2 := Tm.tsubstFastM_cost_le (.head 2 (.var 2)) f
  have h3 := Tm.tsubstFastM_cost_le (.head 2 (.var 1)) f
  simp only [FastTSub.weight, Tm.size, Tm.cofSize, Ty.dshiftFastM_val, Ty.dshiftFast_size]
    at h1 h2 h3
  simp only [quotEqTyFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Ty.tshiftFastM_cost,
    Ty.dshiftFastM_cost, Ty.dshiftFastM_val]
  omega

/-- One step, four shifts of `Q = quot A R`, two shifts of `C`, and five substitutions into `C`
    or its shifts: of a variable twice, of a two-node `papp` twice, and of a five-node
    `quotTrunc` once. -/
theorem quotSetTyFastM_cost_le {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    (quotSetTyFastM (m := Cost) A R C).cost ≤
      1 + 4 * (A.size + A.cofSize + R.size + R.cofSize + 1) + 2 * (C.size + C.cofSize) +
        16 * C.size := by
  have h3 := Ty.tsubstFastM_cost_le (.head 3 (.var 3)) C
  have h4 := Ty.tsubstFastM_cost_le (.head 4 (.var 3)) C
  have h5 := Ty.tsubstFastM_cost_le (.head 5 (.papp (.var 3) (.var 0)))
    (C.dshiftFastM (m := Cost)).val
  have h6 := Ty.tsubstFastM_cost_le (.head 6 (.papp (.var 3) (.var 0)))
    (C.dshiftFastM (m := Cost)).val
  have h7 := Ty.tsubstFastM_cost_le
    (.head 7 (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0)))
    ((C.dshiftFastM (m := Cost)).val.dshiftFastM (m := Cost)).val
  simp only [FastTSub.weight, Tm.size, Tm.cofSize, Ty.dshiftFastM_val, Ty.dshiftFast_size]
    at h3 h4 h5 h6 h7
  simp only [quotSetTyFastM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Ty.tshiftFastM_cost,
    Ty.dshiftFastM_cost, Ty.shiftDTM_cost, Ty.dshiftFastM_val, Ty.dshiftFast_size,
    Ty.dshiftFast_cofSize, Ty.size, Ty.cofSize]
  omega

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## The literal guard and the `succ` count -/

theorem hasLitArgM_val {d n : Nat} (t : Tm d n) : (hasLitArgM (m := Cost) t).val = hasLitArg t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | ((try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [hasLitArgM, hasLitArg, Cost.bind_val, Cost.pure_val] <;>
       simp_all <;> (try rfl) <;> split <;> simp_all)

theorem hasLitArgM_cost_le {d n : Nat} (t : Tm d n) : (hasLitArgM (m := Cost) t).cost ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | ((try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [hasLitArgM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost,
         Tm.size] <;>
       (try split) <;> (try simp only [Cost.pure_cost] at *) <;> omega)

theorem peelSuccM_val {d n : Nat} (t : Tm d n) :
    ∀ j, (peelSuccM (m := Cost) j t).val = peelSucc j t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro j
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [peelSuccM, peelSucc, Cost.bind_val, Cost.pure_val] <;> simp_all)

theorem peelSuccM_cost_le {d n : Nat} (t : Tm d n) :
    ∀ j, (peelSuccM (m := Cost) j t).cost ≤ t.size := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro j
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [peelSuccM, Cost.bind_cost, Cost.tick_cost, Cost.pure_cost, Tm.size] <;>
       (try (have := ‹∀ j, _› (j + 1))) <;> omega)

/-! ## Callback combinators -/

theorem andM_val (a : Cost Bool) (b : Unit → Cost Bool) :
    (andM a b).val = (a.val && (b ()).val) := by
  simp only [andM, Cost.bind_val]
  cases a.val <;> rfl

theorem andM_cost_le (a : Cost Bool) (b : Unit → Cost Bool) :
    (andM a b).cost ≤ a.cost + (b ()).cost := by
  simp only [andM, Cost.bind_cost]
  cases a.val <;> simp only [Cost.pure_cost] <;> omega

theorem convAndM_val (a : Cost (CheckOutcome Bool)) (b : Unit → Cost (CheckOutcome Bool)) :
    (convAndM a b).val = convAnd a.val (fun u => (b u).val) := by
  simp only [convAndM, convAnd, CheckOutcome.bindM_val]
  congr 1; funext ok; cases ok <;> rfl

theorem convBranchesM_val {α : Type} (f : α → Cost (CheckOutcome Bool)) : (l : List α) →
    (convBranchesM l f).val = convBranches l (fun x => (f x).val)
  | [] => rfl
  | x :: xs => by
      simp only [convBranchesM, convBranches, Cost.bind_val, convAndM_val, convBranchesM_val f xs]

/-! ## The literal evaluator's iteration -/

theorem litIterM_val {d n : Nat} {evM : Nat → Tm d n → Cost LitResult}
    {ev : Nat → Tm d n → LitResult} (hev : ∀ b t, (evM b t).val = ev b t) (s : Tm d (n + 2)) :
    ∀ k i r b, (litIterM evM s k i r b).val = litIter ev s k i r b
  | 0, _, _, _ => rfl
  | _ + 1, _, _, 0 => rfl
  | k + 1, i, r, b + 1 => by
      simp only [litIterM, litIter, Cost.bind_val, Tm.tsubst2FastM_val, hev]
      rcases ev b (s.tsubst2Fast (.natLit i) (.natLit r)) with (_ | ⟨_, _⟩) | _ | _
      · rfl
      · exact litIterM_val hev s k (i + 1) _ _
      · rfl
      · rfl

theorem litRecIterM_val {d n : Nat} {evM : Nat → Tm d n → Cost LitResult}
    {ev : Nat → Tm d n → LitResult} (hev : ∀ b t, (evM b t).val = ev b t) (z : Tm d n)
    (s : Tm d (n + 2)) (cnt b : Nat) :
    (litRecIterM evM z s cnt b).val = litRecIter ev z s cnt b := by
  simp only [litRecIterM, litRecIter, Cost.bind_val, CheckOutcome.bindM_val, hev]
  rcases ev b z with (_ | ⟨_, _⟩) | _ | _ <;> simp [CheckOutcome.bind, litIterM_val hev]

theorem litRecM_val {d n : Nat} {evM : Nat → Tm d n → Cost LitResult}
    {ev : Nat → Tm d n → LitResult} (hev : ∀ b t, (evM b t).val = ev b t) (z : Tm d n)
    (s : Tm d (n + 2)) (cnt b : Nat) :
    (litRecM evM z s cnt b).val = litRec ev z s cnt b := by
  simp only [litRecM, litRec, Cost.bind_val, peelSuccM_val, Tm.beqM_val]
  by_cases h : (peelSucc 0 s).2 = .var 0
  · simp [h, hev, litAddF_eq]
  · simp only [h, decide_false, ↓reduceIte]
    cases cnt with
    | zero => simp [hev]
    | succ k =>
        simp only [Cost.bind_val, Tm.tsubst2FastM_val, Tm.beqM_val]
        by_cases h2 : s.tsubst2Fast (.natLit k) (.natRec .nat z s (.natLit k)) =
            s.tsubst2Fast (.natLit k) (.natLit 0)
        · simp [h2, hev]
        · simp [h2, litRecIterM_val hev]

/-! ## The lazy head simplifier and the head checks -/

theorem applyBetaSpineM_val {d n : Nat} (head : Tm d n) (args : List (Tm d n)) :
    (applyBetaSpineM (m := Cost) head args).val = applyBetaSpine head args := by
  simp only [applyBetaSpineM, applyBetaSpine, Cost.bind_val]
  have e : (#[] : Array (Tm d n)) = ⟨[]⟩ := rfl
  simp only [betaSpineStepM_val, e]
  split <;> simp_all [mkAppsM_val]

theorem stripLazyM_val {d n : Nat} (t : Tm d n) : ∀ (Φ : FaceCtx d),
    (∀ args, (stripLazyAppM (m := Cost) Φ t args).val = stripLazyApp Φ t args) ∧
    (stripLazyHeadM (m := Cost) Φ t).val = stripLazyHead Φ t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | (intro Φ
       (try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       refine ⟨fun args => ?_, ?_⟩ <;>
       simp only [stripLazyAppM, stripLazyApp, stripLazyHeadM, stripLazyHead, Cost.bind_val,
         Cost.pure_val, entailsDecM_val, applyBetaSpineM_val, mkAppsM_val] <;>
       repeat' (first | rfl | split | simp_all [applyBetaSpineM_val, Tm.dsubst1FastM_val,
         mkAppsM_val]))

theorem stripLazyHeadM_val {d n : Nat} (Φ : FaceCtx d) (t : Tm d n) :
    (stripLazyHeadM (m := Cost) Φ t).val = stripLazyHead Φ t := (stripLazyM_val t Φ).2

theorem unfoldConstHeadOnceM_val (S : Sig) {d n : Nat} (t : Tm d n) :
    (unfoldConstHeadOnceM (m := Cost) S t).val = unfoldConstHeadOnce S t := by
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | ((try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [unfoldConstHeadOnceM, unfoldConstHeadOnce, Cost.bind_val, Cost.pure_val,
         Sig.lookupM_val] <;>
       (try simp only [*]) <;>
       repeat' (first | rfl | split | simp_all [lvlListLenEqM_val, Tm.lsubstM_val,
         Tm.closedShiftFastM_val]))

theorem sameCoeHitHeadM_val {d n : Nat} (H1 H2 : Ty (d + 1) n) (r1 r1' r2 r2' : Dim d) :
    (sameCoeHitHeadM (m := Cost) H1 H2 r1 r1' r2 r2').val =
      Id.run (sameCoeHitHeadM H1 H2 r1 r1' r2 r2') := by
  simp only [sameCoeHitHeadM, Cost.bind_val, Id.run_bind]
  split <;> simp only [andM_val, andM_id, Ty.beqM_val, Ty.beqM_id, Tm.beqM_val, Tm.beqM_id,
    Cost.pure_val, Id.run_pure]

theorem sameFastHeadM_val {d n : Nat} (t u : Tm d n) :
    (sameFastHeadM (m := Cost) t u).val = sameFastHead t u := by
  show _ = Id.run (sameFastHeadM t u)
  induction t using Tm.rec (motive_1 := fun _ _ _ => True)
  all_goals first
    | trivial
    | ((try cases ‹TmLeaf›) <;> (try cases ‹TmUnOp›) <;> (try cases ‹TmBinOp›) <;>
       (try cases ‹BinderKind›) <;> (try cases ‹TmDim1Op›) <;> (try cases ‹TmTriDim1Op›) <;>
       simp only [sameFastHeadM, Cost.bind_val, Id.run_bind] <;>
       repeat' (first | rfl | split | simp_all [andM_val, andM_id, Ty.beqM_val, Ty.beqM_id,
         Tm.beqM_val, Tm.beqM_id, Lvl.listEqDecM_val, Lvl.listEqDecM_id, sameCoeHitHeadM_val]))

end Feijoa.Kernel
