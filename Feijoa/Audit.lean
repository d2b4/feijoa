import Feijoa
import Feijoa.Cost.Size
import Feijoa.Cost.ElabLet
import Feijoa.Cost.Steps
import Feijoa.Cost.Subst
import Feijoa.Cost.Span
import Feijoa.Cost.ValidateApp
import Feijoa.Cost.ExtractReduce
import Feijoa.Cost.TermEq
import Feijoa.Cost.Reducts
import Feijoa.Cost.CofDec
import Feijoa.Cost.ExtractWhnf
import Feijoa.Cost.KernelWhnf
import Feijoa.Cost.KernelConv
import Feijoa.Cost.ConvRefl
import Feijoa.Cost.ConvD18

/-!
# Feijoa Headline Theorem & Axiom Audit (`Feijoa.Audit`)

This module pins the **exact Lean type signatures** of every headline theorem
claimed in `docs/capability-map.md`, and prints their Lean axiom dependencies
via `#print axioms` for mechanical inspection by `scripts/verify.sh`.

- Any accidental weakening of a theorem statement fails elaboration here.
- `scripts/verify.sh` mechanically enforces:
  1. Zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` everywhere.
  2. Strictly `[propext, Quot.sound]` (zero `Classical.choice`) on every
     theorem in the constructive core (`Syntax`, `Rules`, `Kernel`, `F1 Model`,
     `Frontend` token/char core, `Extract` `CoreIR` & codecs).
  3. Any `Classical.choice` from Lean `4.36.0` UTF-8 `String` I/O boundaries
     (`ADR-05`) is isolated to explicitly audited boundary theorems.
-/

namespace Feijoa.Audit

/-! ## Fragment `F0` (Boolean Path Prototype — Baseline) -/

example :
    ∀ {p d k : Nat} (e : Feijoa.Cubical.Expr p d) (dims : Fin d → Feijoa.Cubical.Dim k)
      (input : Bool) (paths : Fin p → Feijoa.Cubical.Dim k → Bool),
      (e.reduce dims).eval input paths =
        e.interpret ⟨id, fun t y n => if t then y else n⟩ input paths dims :=
  @Feijoa.Cubical.Expr.reduce_correct

example :
    ∀ (checked : Feijoa.Cubical.Checked) (b : Bool),
      checked.program.evalLine b .zero = checked.program.left.evalClosed b ∧
      checked.program.evalLine b .one = checked.program.right.evalClosed b :=
  @Feijoa.Cubical.Checked.endpoints_correct

example :
    ∀ (checked : Feijoa.Cubical.Checked) (input : Bool),
      checked.extract.run input = checked.eval input :=
  @Feijoa.Cubical.Checked.extract_correct

#print axioms Feijoa.Cubical.Expr.reduce_correct
#print axioms Feijoa.Cubical.Checked.endpoints_correct
#print axioms Feijoa.Cubical.Checked.extract_correct

/-! ## Fragment `F1`/`F2` — Layer 1: Dual-Scope Syntax & Substitution Algebra -/

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      A.dsubst Feijoa.Syntax.DSub.id = A :=
  @Feijoa.Syntax.Ty.dsubst_id

example :
    ∀ {m k d n : Nat} (τ : Feijoa.Syntax.DSub m k) (σ : Feijoa.Syntax.DSub k d)
      (A : Feijoa.Syntax.Ty d n),
      (A.dsubst σ).dsubst τ = A.dsubst (τ.comp σ) :=
  @Feijoa.Syntax.Ty.dsubst_comp

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      t.tsubst Feijoa.Syntax.TSub.id = t :=
  @Feijoa.Syntax.Tm.tsubst_id

-- Issue #100: the fused `FastSubst` shift preserves the node count exactly.
example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (A : Feijoa.Syntax.Ty d n),
      (A.shiftDT dcut ddelta hd tcut tdelta hn).size = A.size :=
  @Feijoa.Syntax.Ty.shiftDT_size_eq

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (t : Feijoa.Syntax.Tm d n),
      (t.shiftDT dcut ddelta hd tcut tdelta hn).size = t.size :=
  @Feijoa.Syntax.Tm.shiftDT_size_eq

-- Issue #124: the shift's own source, run in `Cost`, spends exactly one step per node, cofibration
-- nodes included, and computes what production computes in `Id`.
example :
    ∀ {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (φ : Feijoa.Syntax.Cof d),
      (φ.dshiftAtM (m := Feijoa.Cost) dcut ddelta hd).cost = φ.size :=
  @Feijoa.Syntax.Cof.dshiftAtM_cost

example :
    ∀ {d d' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (φ : Feijoa.Syntax.Cof d),
      (φ.dshiftAtM (m := Feijoa.Cost) dcut ddelta hd).val = φ.dshiftAt dcut ddelta hd :=
  @Feijoa.Syntax.Cof.dshiftAtM_val

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (A : Feijoa.Syntax.Ty d n),
      (A.shiftDTM (m := Feijoa.Cost) dcut ddelta hd tcut tdelta hn).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.shiftDTM_cost

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (t : Feijoa.Syntax.Tm d n),
      (t.shiftDTM (m := Feijoa.Cost) dcut ddelta hd tcut tdelta hn).cost = t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.shiftDTM_cost

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (A : Feijoa.Syntax.Ty d n),
      (A.shiftDTM (m := Feijoa.Cost) dcut ddelta hd tcut tdelta hn).val =
        A.shiftDT dcut ddelta hd tcut tdelta hn :=
  @Feijoa.Syntax.Ty.shiftDTM_val

example :
    ∀ {d d' n n' : Nat} (dcut ddelta : Nat) (hd : d + ddelta ≤ d') (tcut tdelta : Nat)
      (hn : n + tdelta ≤ n') (t : Feijoa.Syntax.Tm d n),
      (t.shiftDTM (m := Feijoa.Cost) dcut ddelta hd tcut tdelta hn).val =
        t.shiftDT dcut ddelta hd tcut tdelta hn :=
  @Feijoa.Syntax.Tm.shiftDTM_val

-- Issue #124: the dimension and term substitutions' own sources, run in `Cost`. A dimension
-- substitution spends exactly one step per node, cofibration nodes included; a term substitution
-- spends at most `size * (weight + 1)`, one step per node plus each variable's shift of the term it
-- receives. Each computes what production computes in `Id`.
example :
    ∀ {k0 d0 d : Nat} (s : Feijoa.Syntax.FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
      (φ : Feijoa.Syntax.Cof d),
      (φ.dsubstFastAtM (m := Feijoa.Cost) s dd hd).cost = φ.size :=
  @Feijoa.Syntax.Cof.dsubstFastAtM_cost

example :
    ∀ {k0 d0 d : Nat} (s : Feijoa.Syntax.FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
      (φ : Feijoa.Syntax.Cof d),
      (φ.dsubstFastAtM (m := Feijoa.Cost) s dd hd).val = φ.dsubstFastAt s dd hd :=
  @Feijoa.Syntax.Cof.dsubstFastAtM_val

example :
    ∀ {k0 d0 d n : Nat} (s : Feijoa.Syntax.FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
      (A : Feijoa.Syntax.Ty d n),
      (A.dsubstFastAtM (m := Feijoa.Cost) s dd hd).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.dsubstFastAtM_cost

example :
    ∀ {k0 d0 d n : Nat} (s : Feijoa.Syntax.FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
      (t : Feijoa.Syntax.Tm d n),
      (t.dsubstFastAtM (m := Feijoa.Cost) s dd hd).cost = t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.dsubstFastAtM_cost

example :
    ∀ {k0 d0 d n : Nat} (s : Feijoa.Syntax.FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
      (A : Feijoa.Syntax.Ty d n),
      (A.dsubstFastAtM (m := Feijoa.Cost) s dd hd).val = A.dsubstFastAt s dd hd :=
  @Feijoa.Syntax.Ty.dsubstFastAtM_val

example :
    ∀ {k0 d0 d n : Nat} (s : Feijoa.Syntax.FastDSub k0 d0) (dd : Nat) (hd : d0 + dd = d)
      (t : Feijoa.Syntax.Tm d n),
      (t.dsubstFastAtM (m := Feijoa.Cost) s dd hd).val = t.dsubstFastAt s dd hd :=
  @Feijoa.Syntax.Tm.dsubstFastAtM_val

example :
    ∀ {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Feijoa.Syntax.Tm d0 m0),
      (Feijoa.Syntax.shiftTermM (m := Feijoa.Cost) dd td hd u).cost ≤ u.size + u.cofSize :=
  @Feijoa.Syntax.shiftTermM_cost_le

example :
    ∀ {d0 m0 d : Nat} (dd td : Nat) (hd : d0 + dd = d) (u : Feijoa.Syntax.Tm d0 m0),
      (Feijoa.Syntax.shiftTermM (m := Feijoa.Cost) dd td hd u).val =
        Feijoa.Syntax.shiftTerm dd td hd u :=
  @Feijoa.Syntax.shiftTermM_val

example :
    ∀ {d0 m0 n0 d n : Nat} (s : Feijoa.Syntax.FastTSub d0 m0 n0) (dd td : Nat)
      (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n),
      (s.applyVarM (m := Feijoa.Cost) dd td hd hn x).cost ≤ s.weight :=
  @Feijoa.Syntax.FastTSub.applyVarM_cost_le

example :
    ∀ {d0 m0 n0 d n : Nat} (s : Feijoa.Syntax.FastTSub d0 m0 n0) (dd td : Nat)
      (hd : d0 + dd = d) (hn : n0 + td = n) (x : Fin n),
      (s.applyVarM (m := Feijoa.Cost) dd td hd hn x).val = s.applyVar dd td hd hn x :=
  @Feijoa.Syntax.FastTSub.applyVarM_val

example :
    ∀ {d0 m0 n0 d n : Nat} (s : Feijoa.Syntax.FastTSub d0 m0 n0) (dd td : Nat)
      (hd : d0 + dd = d) (hn : n0 + td = n) (A : Feijoa.Syntax.Ty d n),
      (A.tsubstFastAtM (m := Feijoa.Cost) s dd td hd hn).cost ≤ A.size * (s.weight + 1) :=
  @Feijoa.Syntax.Ty.tsubstFastAtM_cost_le

example :
    ∀ {d0 m0 n0 d n : Nat} (s : Feijoa.Syntax.FastTSub d0 m0 n0) (dd td : Nat)
      (hd : d0 + dd = d) (hn : n0 + td = n) (t : Feijoa.Syntax.Tm d n),
      (t.tsubstFastAtM (m := Feijoa.Cost) s dd td hd hn).cost ≤ t.size * (s.weight + 1) :=
  @Feijoa.Syntax.Tm.tsubstFastAtM_cost_le

example :
    ∀ {d0 m0 n0 d n : Nat} (s : Feijoa.Syntax.FastTSub d0 m0 n0) (dd td : Nat)
      (hd : d0 + dd = d) (hn : n0 + td = n) (A : Feijoa.Syntax.Ty d n),
      (A.tsubstFastAtM (m := Feijoa.Cost) s dd td hd hn).val = A.tsubstFastAt s dd td hd hn :=
  @Feijoa.Syntax.Ty.tsubstFastAtM_val

example :
    ∀ {d0 m0 n0 d n : Nat} (s : Feijoa.Syntax.FastTSub d0 m0 n0) (dd td : Nat)
      (hd : d0 + dd = d) (hn : n0 + td = n) (t : Feijoa.Syntax.Tm d n),
      (t.tsubstFastAtM (m := Feijoa.Cost) s dd td hd hn).val = t.tsubstFastAt s dd td hd hn :=
  @Feijoa.Syntax.Tm.tsubstFastAtM_val

-- Issue #124: the no-binder shorthands' counted sources (`Feijoa.Syntax.FastSubst.Counted`) and the
-- extraction reducer's cofibration evaluator. Shifts and dimension substitutions take exactly
-- `size + cofSize` steps, term substitutions at most `size * (weight + 1)`, and the evaluator at
-- most one step per `Cof` node; each computes production's value.
example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      (A.tshiftFastM (m := Feijoa.Cost)).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.tshiftFastM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n), (A.tshiftFastM (m := Feijoa.Cost)).val = A.tshiftFast :=
  @Feijoa.Syntax.Ty.tshiftFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      (A.dshiftFastM (m := Feijoa.Cost)).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.dshiftFastM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n), (A.dshiftFastM (m := Feijoa.Cost)).val = A.dshiftFast :=
  @Feijoa.Syntax.Ty.dshiftFastM_val

example :
    ∀ {k d n : Nat} (s : Feijoa.Syntax.FastDSub k d) (A : Feijoa.Syntax.Ty d n),
      (A.dsubstFastM (m := Feijoa.Cost) s).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.dsubstFastM_cost

example :
    ∀ {k d n : Nat} (s : Feijoa.Syntax.FastDSub k d) (A : Feijoa.Syntax.Ty d n),
      (A.dsubstFastM (m := Feijoa.Cost) s).val = A.dsubstFast s :=
  @Feijoa.Syntax.Ty.dsubstFastM_val

example :
    ∀ {d k n : Nat} (s : Feijoa.Syntax.FastTSub d k n) (A : Feijoa.Syntax.Ty d n),
      (A.tsubstFastM (m := Feijoa.Cost) s).cost ≤ A.size * (s.weight + 1) :=
  @Feijoa.Syntax.Ty.tsubstFastM_cost_le

example :
    ∀ {d k n : Nat} (s : Feijoa.Syntax.FastTSub d k n) (A : Feijoa.Syntax.Ty d n),
      (A.tsubstFastM (m := Feijoa.Cost) s).val = A.tsubstFast s :=
  @Feijoa.Syntax.Ty.tsubstFastM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      (t.tshiftFastM (m := Feijoa.Cost)).cost = t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.tshiftFastM_cost

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n), (t.tshiftFastM (m := Feijoa.Cost)).val = t.tshiftFast :=
  @Feijoa.Syntax.Tm.tshiftFastM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      (t.dshiftFastM (m := Feijoa.Cost)).cost = t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.dshiftFastM_cost

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n), (t.dshiftFastM (m := Feijoa.Cost)).val = t.dshiftFast :=
  @Feijoa.Syntax.Tm.dshiftFastM_val

example :
    ∀ {k d n : Nat} (s : Feijoa.Syntax.FastDSub k d) (t : Feijoa.Syntax.Tm d n),
      (t.dsubstFastM (m := Feijoa.Cost) s).cost = t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.dsubstFastM_cost

example :
    ∀ {k d n : Nat} (s : Feijoa.Syntax.FastDSub k d) (t : Feijoa.Syntax.Tm d n),
      (t.dsubstFastM (m := Feijoa.Cost) s).val = t.dsubstFast s :=
  @Feijoa.Syntax.Tm.dsubstFastM_val

example :
    ∀ {d k n : Nat} (s : Feijoa.Syntax.FastTSub d k n) (t : Feijoa.Syntax.Tm d n),
      (t.tsubstFastM (m := Feijoa.Cost) s).cost ≤ t.size * (s.weight + 1) :=
  @Feijoa.Syntax.Tm.tsubstFastM_cost_le

example :
    ∀ {d k n : Nat} (s : Feijoa.Syntax.FastTSub d k n) (t : Feijoa.Syntax.Tm d n),
      (t.tsubstFastM (m := Feijoa.Cost) s).val = t.tsubstFast s :=
  @Feijoa.Syntax.Tm.tsubstFastM_val

example :
    ∀ {d : Nat} (φ : Feijoa.Syntax.Cof d),
      (Feijoa.Extract.extCofSatIdBoolM (m := Feijoa.Cost) φ).cost ≤ φ.size :=
  @Feijoa.Extract.extCofSatIdBoolM_cost_le

example :
    ∀ {d : Nat} (φ : Feijoa.Syntax.Cof d),
      (Feijoa.Extract.extCofSatIdBoolM (m := Feijoa.Cost) φ).val = Feijoa.Extract.extCofSatIdBool φ :=
  @Feijoa.Extract.extCofSatIdBoolM_val

-- Issue #321 (#124): the cofibration solver's counted sources (`Feijoa.Cost.CofDec`). The search
-- is bounded by the consistent prefixes it visits times the work of one visit per level.

example :
    ∀ {α : Type} (xs ys : List α), (Feijoa.Rules.listAppendM (m := Feijoa.Cost) xs ys).cost = xs.length + 1 :=
  @Feijoa.Rules.listAppendM_cost

example :
    ∀ {α : Type} (xs ys : List α), (Feijoa.Rules.listAppendM (m := Feijoa.Cost) xs ys).val = xs ++ ys :=
  @Feijoa.Rules.listAppendM_val

example :
    ∀ {α : Type} (f : α → Feijoa.Cost Bool) (xs : List α),
      (Feijoa.Rules.listAllM f xs).cost ≤ (xs.map fun x => (f x).cost + 1).sum + 1 :=
  @Feijoa.Rules.listAllM_cost_le

example :
    ∀ {α : Type} (f : α → Feijoa.Cost Bool) (xs : List α),
      (Feijoa.Rules.listAllM f xs).val = xs.all fun x => (f x).val :=
  @Feijoa.Rules.listAllM_val

example :
    ∀ {α : Type} (f : α → Feijoa.Cost Bool) (xs : List α),
      (Feijoa.Rules.listAnyM f xs).cost ≤ (xs.map fun x => (f x).cost + 1).sum + 1 :=
  @Feijoa.Rules.listAnyM_cost_le

example :
    ∀ {α : Type} (f : α → Feijoa.Cost Bool) (xs : List α),
      (Feijoa.Rules.listAnyM f xs).val = xs.any fun x => (f x).val :=
  @Feijoa.Rules.listAnyM_val

example :
    ∀ {d : Nat} (C : List (Feijoa.Rules.DimEqn (d + 1))),
      (Feijoa.Rules.keep0M (m := Feijoa.Cost) C).cost ≤ C.length + 1 :=
  @Feijoa.Rules.keep0M_cost_le

example :
    ∀ {d : Nat} (C : List (Feijoa.Rules.DimEqn (d + 1))),
      (Feijoa.Rules.keep0M (m := Feijoa.Cost) C).val = Feijoa.Rules.keep0 C :=
  @Feijoa.Rules.keep0M_val

example :
    ∀ {d : Nat} (C : List (Feijoa.Rules.DimEqn (d + 1))),
      (Feijoa.Rules.down0M (m := Feijoa.Cost) C).cost = C.length + 1 :=
  @Feijoa.Rules.down0M_cost

example :
    ∀ {d : Nat} (C : List (Feijoa.Rules.DimEqn (d + 1))),
      (Feijoa.Rules.down0M (m := Feijoa.Cost) C).val = Feijoa.Rules.down0 C :=
  @Feijoa.Rules.down0M_val

example :
    ∀ {d : Nat} (xs : List (List (Feijoa.Rules.DimEqn (d + 1)))),
      (Feijoa.Rules.keepDown0M (m := Feijoa.Cost) xs).cost ≤ (xs.map fun C => 2 * C.length + 3).sum + 1 :=
  @Feijoa.Rules.keepDown0M_cost_le

example :
    ∀ {d : Nat} (xs : List (List (Feijoa.Rules.DimEqn (d + 1)))),
      (Feijoa.Rules.keepDown0M (m := Feijoa.Cost) xs).val = (xs.filter Feijoa.Rules.keep0).map Feijoa.Rules.down0 :=
  @Feijoa.Rules.keepDown0M_val

example :
    ∀ {α : Type} (C : List α) (ys rest : List (List α)),
      (Feijoa.Rules.prefixOntoM (m := Feijoa.Cost) C ys rest).cost = ys.length * (C.length + 2) + 1 :=
  @Feijoa.Rules.prefixOntoM_cost

example :
    ∀ {α : Type} (C : List α) (ys rest : List (List α)),
      (Feijoa.Rules.prefixOntoM (m := Feijoa.Cost) C ys rest).val = ys.map (C ++ ·) ++ rest :=
  @Feijoa.Rules.prefixOntoM_val

example :
    ∀ {α : Type} (xs ys : List (List α)),
      (Feijoa.Rules.productM (m := Feijoa.Cost) xs ys).cost =
        (xs.map fun C => ys.length * (C.length + 2) + 2).sum + 1 :=
  @Feijoa.Rules.productM_cost

example :
    ∀ {α : Type} (xs ys : List (List α)),
      (Feijoa.Rules.productM (m := Feijoa.Cost) xs ys).val = xs.flatMap fun C => ys.map (C ++ ·) :=
  @Feijoa.Rules.productM_val

example :
    ∀ {d : Nat} (a : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.cofNfM (m := Feijoa.Cost) a).cost ≤ a.size * Feijoa.Rules.cofNfBound a :=
  @Feijoa.Rules.cofNfM_cost_le

example :
    ∀ {d : Nat} (a : Feijoa.Syntax.Cof d), (Feijoa.Rules.cofNfM (m := Feijoa.Cost) a).val = Feijoa.Rules.cofNf a :=
  @Feijoa.Rules.cofNfM_val

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      (Feijoa.Rules.cofNfListM (m := Feijoa.Cost) Φ).cost =
        (Φ.map fun φ => (Feijoa.Rules.cofNfM (m := Feijoa.Cost) φ).cost + 1).sum + 1 :=
  @Feijoa.Rules.cofNfListM_cost

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      (Feijoa.Rules.cofNfListM (m := Feijoa.Cost) Φ).val = Φ.map Feijoa.Rules.cofNf :=
  @Feijoa.Rules.cofNfListM_val

example :
    ∀ (d rem : Nat) (acc : Array (Feijoa.Syntax.Dim d)) (h : acc.size + rem = d),
      (Feijoa.Rules.mkUnifierIdLoopM (m := Feijoa.Cost) d rem acc h).cost = rem + 1 :=
  @Feijoa.Rules.mkUnifierIdLoopM_cost

example :
    ∀ (d rem : Nat) (acc : Array (Feijoa.Syntax.Dim d)) (h : acc.size + rem = d),
      (Feijoa.Rules.mkUnifierIdLoopM (m := Feijoa.Cost) d rem acc h).val = Feijoa.Rules.mkUnifierIdLoop d rem acc h :=
  @Feijoa.Rules.mkUnifierIdLoopM_val

example :
    ∀ (d : Nat), (Feijoa.Rules.DimUnifier.idM (m := Feijoa.Cost) d).cost = d + 1 :=
  @Feijoa.Rules.DimUnifier.idM_cost

example :
    ∀ (d : Nat), (Feijoa.Rules.DimUnifier.idM (m := Feijoa.Cost) d).val = Feijoa.Rules.DimUnifier.id d :=
  @Feijoa.Rules.DimUnifier.idM_val

example :
    ∀ {d : Nat} (n : Fin d) (t : Feijoa.Syntax.Dim d) (k : Nat) (vals : Array (Feijoa.Syntax.Dim d))
      (hsize : vals.size = d) (hk : k ≤ d),
      (Feijoa.Rules.assignUnifierLoopM (m := Feijoa.Cost) n t k vals hsize hk).cost = k + 1 :=
  @Feijoa.Rules.assignUnifierLoopM_cost

example :
    ∀ {d : Nat} (n : Fin d) (t : Feijoa.Syntax.Dim d) (k : Nat) (vals : Array (Feijoa.Syntax.Dim d))
      (hsize : vals.size = d) (hk : k ≤ d),
      (Feijoa.Rules.assignUnifierLoopM (m := Feijoa.Cost) n t k vals hsize hk).val =
        Id.run (Feijoa.Rules.assignUnifierLoopM n t k vals hsize hk) :=
  @Feijoa.Rules.assignUnifierLoopM_val

example :
    ∀ {d : Nat} (θ : Feijoa.Rules.DimUnifier d) (n : Fin d) (t : Feijoa.Syntax.Dim d),
      (θ.assignM (m := Feijoa.Cost) n t).cost = d + 1 :=
  @Feijoa.Rules.DimUnifier.assignM_cost

example :
    ∀ {d : Nat} (θ : Feijoa.Rules.DimUnifier d) (n : Fin d) (t : Feijoa.Syntax.Dim d),
      (θ.assignM (m := Feijoa.Cost) n t).val = θ.assign n t :=
  @Feijoa.Rules.DimUnifier.assignM_val

example :
    ∀ {d : Nat} (θ : Feijoa.Rules.DimUnifier d) (C : List (Feijoa.Rules.DimEqn d)),
      (Feijoa.Rules.cofSolveFastM (m := Feijoa.Cost) θ C).cost ≤ C.length * (d + 2) + 1 :=
  @Feijoa.Rules.cofSolveFastM_cost_le

example :
    ∀ {d : Nat} (θ : Feijoa.Rules.DimUnifier d) (C : List (Feijoa.Rules.DimEqn d)),
      (Feijoa.Rules.cofSolveFastM (m := Feijoa.Cost) θ C).val = Feijoa.Rules.cofSolveFast θ C :=
  @Feijoa.Rules.cofSolveFastM_val

example :
    ∀ {d : Nat} (aNf : List (List (Feijoa.Rules.DimEqn d))) (θ : Feijoa.Rules.DimUnifier d),
      (Feijoa.Rules.goalSatisfiedM (m := Feijoa.Cost) aNf θ).cost ≤ (aNf.map fun D => D.length + 2).sum + 1 :=
  @Feijoa.Rules.goalSatisfiedM_cost_le

example :
    ∀ {d : Nat} (aNf : List (List (Feijoa.Rules.DimEqn d))) (θ : Feijoa.Rules.DimUnifier d),
      (Feijoa.Rules.goalSatisfiedM (m := Feijoa.Cost) aNf θ).val = Feijoa.Rules.goalSatisfied aNf θ :=
  @Feijoa.Rules.goalSatisfiedM_val

example :
    ∀ {d : Nat} (Ds : List (List (List (Feijoa.Rules.DimEqn d)))) (θ : Feijoa.Syntax.DSub d d)
      (pre : List (Feijoa.Rules.DimEqn d)), Feijoa.Rules.cofSolve Feijoa.Syntax.DSub.id pre = some θ →
        ∀ C ∈ Feijoa.Rules.consistentPrefixes θ pre Ds, (Feijoa.Rules.cofSolve Feijoa.Syntax.DSub.id C).isSome :=
  @Feijoa.Rules.consistentPrefixes_solvable

example :
    ∀ {d : Nat} (aNf : List (List (Feijoa.Rules.DimEqn d))) (Ds : List (List (List (Feijoa.Rules.DimEqn d))))
      (θ : Feijoa.Rules.DimUnifier d),
      (Feijoa.Rules.entailsDfsM (m := Feijoa.Cost) aNf Ds θ).cost ≤
        (Feijoa.Rules.consistentPrefixes θ.toDSub [] Ds).length * Feijoa.Rules.searchWork d aNf Ds :=
  @Feijoa.Rules.entailsDfsM_cost_le

example :
    ∀ {d : Nat} (aNf : List (List (Feijoa.Rules.DimEqn d))) (Ds : List (List (List (Feijoa.Rules.DimEqn d))))
      (θ : Feijoa.Rules.DimUnifier d),
      (Feijoa.Rules.entailsDfsM (m := Feijoa.Cost) aNf Ds θ).val = Feijoa.Rules.entailsDfs aNf Ds θ :=
  @Feijoa.Rules.entailsDfsM_val

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.entailsFastM (m := Feijoa.Cost) d Φ a).cost ≤
        ((a :: Φ).map fun φ => φ.size * Feijoa.Rules.cofNfBound φ + 1).sum + d + 2 +
          (Feijoa.Rules.consistentPrefixes Feijoa.Syntax.DSub.id [] (Φ.map Feijoa.Rules.cofNf)).length *
            Feijoa.Rules.searchWork d (Feijoa.Rules.cofNf a) (Φ.map Feijoa.Rules.cofNf) :=
  @Feijoa.Rules.entailsFastM_cost_le

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.entailsFastM (m := Feijoa.Cost) d Φ a).val = Feijoa.Rules.entailsFast d Φ a :=
  @Feijoa.Rules.entailsFastM_val

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.entailsDecM (m := Feijoa.Cost) d Φ a).cost ≤
        ((a :: Φ).map fun φ => φ.size * Feijoa.Rules.cofNfBound φ + 1).sum + d + 2 +
          (Feijoa.Rules.consistentPrefixes Feijoa.Syntax.DSub.id [] (Φ.map Feijoa.Rules.cofNf)).length *
            Feijoa.Rules.searchWork d (Feijoa.Rules.cofNf a) (Φ.map Feijoa.Rules.cofNf) :=
  @Feijoa.Rules.entailsDecM_cost_le

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.entailsDecM (m := Feijoa.Cost) d Φ a).val = Feijoa.Rules.entailsDec d Φ a :=
  @Feijoa.Rules.entailsDecM_val

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a b : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.cofEqDecM (m := Feijoa.Cost) d Φ a b).cost ≤
        1 + (Feijoa.Rules.entailsDecM (m := Feijoa.Cost) d (a :: Φ) b).cost +
          (Feijoa.Rules.entailsDecM (m := Feijoa.Cost) d (b :: Φ) a).cost :=
  @Feijoa.Rules.cofEqDecM_cost_le

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a b : Feijoa.Syntax.Cof d),
      (Feijoa.Rules.cofEqDecM (m := Feijoa.Cost) d Φ a b).val = Feijoa.Rules.cofEqDec d Φ a b :=
  @Feijoa.Rules.cofEqDecM_val

example :
    ∀ {α : Type} (D : List (List α)) (k : Nat),
      (Feijoa.Rules.choices (List.replicate k D)).length = D.length ^ k :=
  @Feijoa.Rules.choices_replicate_length

example :
    let D : List (List (Feijoa.Rules.DimEqn 1)) := [[(.var 0, .zero)], [(.var 0, .one)]]
    let Ds := List.replicate 12 D
    (Feijoa.Rules.consistentPrefixes Feijoa.Syntax.DSub.id [] Ds).length = 25 ∧
      Feijoa.Rules.searchWork 1 [] Ds = 12 ∧ (Feijoa.Rules.choices Ds).length = 4096 ∧
      (Feijoa.Rules.consistentPrefixes Feijoa.Syntax.DSub.id [] Ds).length *
          Feijoa.Rules.searchWork 1 [] Ds < (Feijoa.Rules.choices Ds).length :=
  Feijoa.Rules.consistentPrefixes_copies

-- Issue #321 (#124): conversion's branches under a face context. `faceSubsts` lists the unifiers of
-- the solvable branches with the array unifier and the pruning search, in the consistent prefixes.

example :
    ∀ {α β : Type} (f : α → β → Feijoa.Cost β) (init : β) (g : α → Nat),
      (∀ x b, (f x b).cost ≤ g x) → ∀ (xs : List α),
        (Feijoa.Rules.listFoldrM f init xs).cost ≤ (xs.map fun x => g x + 1).sum + 1 :=
  @Feijoa.Rules.listFoldrM_cost_le

example :
    ∀ {α β : Type} (f : α → β → Feijoa.Cost β) (init : β) (xs : List α),
      (Feijoa.Rules.listFoldrM f init xs).val = xs.foldr (fun x acc => (f x acc).val) init :=
  @Feijoa.Rules.listFoldrM_val

example :
    ∀ {d : Nat} (Ds : List (List (List (Feijoa.Rules.DimEqn d)))) (θ : Feijoa.Rules.DimUnifier d)
      (rest : List (Feijoa.Syntax.DSub d d)),
      (Feijoa.Rules.consistentSubstsM (m := Feijoa.Cost) Ds θ rest).cost ≤
        (Feijoa.Rules.consistentPrefixes θ.toDSub [] Ds).length * Feijoa.Rules.searchWork d [] Ds :=
  @Feijoa.Rules.consistentSubstsM_cost_le

example :
    ∀ {d : Nat} (Ds : List (List (List (Feijoa.Rules.DimEqn d)))) (θ : Feijoa.Rules.DimUnifier d)
      (rest : List (Feijoa.Syntax.DSub d d)),
      (Feijoa.Rules.consistentSubstsM (m := Feijoa.Cost) Ds θ rest).val =
        Id.run (Feijoa.Rules.consistentSubstsM Ds θ rest) :=
  @Feijoa.Rules.consistentSubstsM_val

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      (Feijoa.Rules.faceSubstsM (m := Feijoa.Cost) d Φ).cost ≤
        (Φ.map fun φ => φ.size * Feijoa.Rules.cofNfBound φ + 1).sum + d + 3 +
          (Feijoa.Rules.consistentPrefixes Feijoa.Syntax.DSub.id [] (Φ.map Feijoa.Rules.cofNf)).length *
            Feijoa.Rules.searchWork d [] (Φ.map Feijoa.Rules.cofNf) :=
  @Feijoa.Rules.faceSubstsM_cost_le

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      (Feijoa.Rules.faceSubstsM (m := Feijoa.Cost) d Φ).val = Feijoa.Rules.faceSubsts d Φ :=
  @Feijoa.Rules.faceSubstsM_val

example :
    let D : List (List (Feijoa.Rules.DimEqn 1)) := [[(.var 0, .zero)], [(.var 0, .one)]]
    let Ds := List.replicate 12 D
    (Feijoa.Rules.consistentSubstsM (m := Feijoa.Cost) Ds (Feijoa.Rules.DimUnifier.id 1) []).cost ≤ 300 ∧
      300 < (Feijoa.Rules.choices Ds).length :=
  Feijoa.Rules.consistentSubstsM_copies

-- Issue #327: the kernel reducer production runs is the `Id` run of counted sources
-- (`Feijoa.Kernel.Eval.Run`), and the counts of its helper sources (`Feijoa.Cost.KernelWhnf`).

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (A : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.whnfTyFast fuel S Φ Γ A = Feijoa.Kernel.whnfTy fuel S Φ Γ A :=
  @Feijoa.Kernel.whnfTyFast_eq

example :
    ∀ (fuel : Nat) (u : Bool) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
      Feijoa.Kernel.whnfTmFast fuel u S Φ Γ t = Feijoa.Kernel.whnfTm fuel u S Φ Γ t :=
  @Feijoa.Kernel.whnfTmFast_eq

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
        {Γ : Feijoa.Syntax.Ctx d n} {A A' : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyWf S Φ Γ A →
        Feijoa.Kernel.whnfTyFast fuel S Φ Γ A = .ok A' →
        Feijoa.Rules.TyEq S Φ Γ A A' ∧ Feijoa.Rules.TyWf S Φ Γ A' :=
  @Feijoa.Kernel.whnfTyFast_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t t' : Feijoa.Syntax.Tm d n} {T : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t T → Feijoa.Kernel.whnfTmFast fuel unfoldConst S Φ Γ t = .ok t' →
        Feijoa.Rules.TmEq S Φ Γ t t' T ∧ Feijoa.Rules.HasType S Φ Γ t' T :=
  @Feijoa.Kernel.whnfTmFast_sound

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
      (A : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.OutcomeLe (Feijoa.Kernel.whnfTyFast f₁ S Φ Γ A) (Feijoa.Kernel.whnfTyFast f₂ S Φ Γ A) :=
  @Feijoa.Kernel.whnfTyFast_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ (u : Bool) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
      Feijoa.Kernel.OutcomeLe (Feijoa.Kernel.whnfTmFast f₁ u S Φ Γ t) (Feijoa.Kernel.whnfTmFast f₂ u S Φ Γ t) :=
  @Feijoa.Kernel.whnfTmFast_mono

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      (Feijoa.Syntax.FaceCtx.dshiftFastM (m := Feijoa.Cost) Φ).val = Feijoa.Syntax.FaceCtx.dshiftFast Φ :=
  @Feijoa.Syntax.FaceCtx.dshiftFastM_val

example :
    ∀ {d n : Nat} (Γ : Feijoa.Syntax.Ctx d n), (Feijoa.Syntax.Ctx.dshiftFastM (m := Feijoa.Cost) Γ).val = Feijoa.Syntax.Ctx.dshiftFast Γ :=
  @Feijoa.Syntax.Ctx.dshiftFastM_val

example :
    ∀ {d n : Nat} (Γ : Feijoa.Syntax.Ctx d n) (x : Fin n),
      (Γ.lookupFastM (m := Feijoa.Cost) x).val = Γ.lookupFast x :=
  @Feijoa.Syntax.Ctx.lookupFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty 0 0),
      (A.closedShiftFastM (m := Feijoa.Cost) (d := d) (n := n)).val = A.closedShiftFast :=
  @Feijoa.Syntax.Ty.closedShiftFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d (n + 1)) (u : Feijoa.Syntax.Tm d n),
      (A.tsubst1FastM (m := Feijoa.Cost) u).cost ≤ A.size * (u.size + u.cofSize + 1) :=
  @Feijoa.Syntax.Ty.tsubst1FastM_cost_le

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d (n + 1)) (u : Feijoa.Syntax.Tm d n),
      (A.tsubst1FastM (m := Feijoa.Cost) u).val = A.tsubst1Fast u :=
  @Feijoa.Syntax.Ty.tsubst1FastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d (n + 2)) (u1 u0 : Feijoa.Syntax.Tm d n),
      (A.tsubst2FastM (m := Feijoa.Cost) u1 u0).cost ≤
        A.size * ((u1.size + u1.cofSize) + (u0.size + u0.cofSize) + 1) :=
  @Feijoa.Syntax.Ty.tsubst2FastM_cost_le

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d (n + 2)) (u1 u0 : Feijoa.Syntax.Tm d n),
      (A.tsubst2FastM (m := Feijoa.Cost) u1 u0).val = A.tsubst2Fast u1 u0 :=
  @Feijoa.Syntax.Ty.tsubst2FastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty (d + 1) n) (r : Feijoa.Syntax.Dim d),
      (A.dsubst1FastM (m := Feijoa.Cost) r).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.dsubst1FastM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty (d + 1) n) (r : Feijoa.Syntax.Dim d),
      (A.dsubst1FastM (m := Feijoa.Cost) r).val = A.dsubst1Fast r :=
  @Feijoa.Syntax.Ty.dsubst1FastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty (d + 2) n) (a0 a1 : Feijoa.Syntax.Tm (d + 1) n) (r r' : Feijoa.Syntax.Dim d)
      (φ : Feijoa.Syntax.Cof d) (t : Feijoa.Syntax.Tm (d + 1) n) (b : Feijoa.Syntax.Tm d n),
      (Feijoa.Syntax.comPathPReductFastM (m := Feijoa.Cost) A a0 a1 r r' φ t b).cost =
        1 + φ.size + φ.dshiftFast.size + (t.size + t.cofSize) + (a0.size + a0.cofSize) +
          (a1.size + a1.cofSize) + (b.size + b.cofSize) + (A.size + A.cofSize) :=
  @Feijoa.Syntax.comPathPReductFastM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty (d + 2) n) (a0 a1 : Feijoa.Syntax.Tm (d + 1) n) (r r' : Feijoa.Syntax.Dim d)
      (φ : Feijoa.Syntax.Cof d) (t : Feijoa.Syntax.Tm (d + 1) n) (b : Feijoa.Syntax.Tm d n),
      (Feijoa.Syntax.comPathPReductFastM (m := Feijoa.Cost) A a0 a1 r r' φ t b).val =
        Feijoa.Syntax.comPathPReductFast A a0 a1 r r' φ t b :=
  @Feijoa.Syntax.comPathPReductFastM_val

example :
    ∀ (ls : List Feijoa.Syntax.Lvl) (k : Nat),
      (Feijoa.Kernel.lvlListLenEqM (m := Feijoa.Cost) ls k).val = decide (ls.length = k) :=
  @Feijoa.Kernel.lvlListLenEqM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty (d + 1) n),
      (Feijoa.Kernel.tyDown0M (m := Feijoa.Cost) A).cost ≤
        1 + (A.size + A.cofSize) + ((A.dsubst1Fast .zero).size + (A.dsubst1Fast .zero).cofSize) +
          ((A.dsubst1Fast .zero).dshiftFast.size + (A.dsubst1Fast .zero).dshiftFast.cofSize +
            (A.dsubst1Fast .zero).dshiftFast.lvlSize) :=
  @Feijoa.Kernel.tyDown0M_cost_le

example :
    ∀ {d n : Nat} {wM : Feijoa.Syntax.Ty d n → Feijoa.Cost (Feijoa.Kernel.CheckOutcome (Feijoa.Syntax.Ty d n))} {W : Nat},
      (∀ A, (wM A).cost ≤ W) → ∀ (A : Feijoa.Syntax.Ty d n), (Feijoa.Kernel.decodeIfF3TyM wM A).cost ≤ W + 1 :=
  @Feijoa.Kernel.decodeIfF3TyM_cost_le

example :
    ∀ {d n : Nat} {wM : Feijoa.Syntax.Ty d n → Feijoa.Cost (Feijoa.Kernel.CheckOutcome (Feijoa.Syntax.Ty d n))}
      {w : Feijoa.Syntax.Ty d n → Feijoa.Kernel.CheckOutcome (Feijoa.Syntax.Ty d n)},
      (∀ A, (wM A).val = w A) → ∀ (A : Feijoa.Syntax.Ty d n),
      (Feijoa.Kernel.decodeIfF3TyM wM A).val = Feijoa.Kernel.decodeIfF3Ty w A :=
  @Feijoa.Kernel.decodeIfF3TyM_val

example :
    ∀ {d n : Nat} {A : Feijoa.Syntax.Ty (d + 1) n} {A0 : Feijoa.Syntax.Ty d n},
      Feijoa.Kernel.tyDown0 A = some A0 → A0.dshift = A :=
  @Feijoa.Kernel.dshift_tyDown0

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      (Feijoa.Syntax.FaceCtx.dshiftFastM (m := Feijoa.Cost) Φ).cost =
        Φ.length + 1 + (Φ.map Feijoa.Syntax.Cof.size).sum :=
  @Feijoa.Syntax.FaceCtx.dshiftFastM_cost

example :
    ∀ {d n : Nat} (Γ : Feijoa.Syntax.Ctx d n),
      (Feijoa.Syntax.Ctx.dshiftFastM (m := Feijoa.Cost) Γ).cost = n + 1 + Γ.weight :=
  @Feijoa.Syntax.Ctx.dshiftFastM_cost

example :
    ∀ {d n : Nat} (Γ : Feijoa.Syntax.Ctx d n) (x : Fin n),
      (Γ.lookupFastM (m := Feijoa.Cost) x).cost ≤ x.val + 1 + Γ.weight :=
  @Feijoa.Syntax.Ctx.lookupFastM_cost_le

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty 0 0),
      (A.closedShiftFastM (m := Feijoa.Cost) (d := d) (n := n)).cost ≤ A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.closedShiftFastM_cost_le

example :
    ∀ (ls : List Feijoa.Syntax.Lvl) (k : Nat),
      (Feijoa.Kernel.lvlListLenEqM (m := Feijoa.Cost) ls k).cost = min ls.length k + 1 :=
  @Feijoa.Kernel.lvlListLenEqM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty (d + 1) n),
      (Feijoa.Kernel.tyDown0M (m := Feijoa.Cost) A).val = Feijoa.Kernel.tyDown0 A :=
  @Feijoa.Kernel.tyDown0M_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n) {wM : Feijoa.Syntax.Ty d n →
        Feijoa.Cost (Feijoa.Kernel.CheckOutcome (Feijoa.Syntax.Ty d n))}
      {w : Feijoa.Syntax.Ty d n → Feijoa.Kernel.CheckOutcome (Feijoa.Syntax.Ty d n)},
      (∀ A, (wM A).val = w A) → ∀ (S : Feijoa.Syntax.Sig) (Γ : Feijoa.Syntax.Ctx d n),
      (Feijoa.Kernel.synthNeutralTyWithM wM S Γ t).val = Feijoa.Kernel.synthNeutralTyWith w S Γ t :=
  @Feijoa.Kernel.synthNeutralTyWithM_val

-- Issue #340: conversion production runs is the `Id` run of counted sources
-- (`Feijoa.Kernel.Conv.Run`), and the values and counts of its helper sources
-- (`Feijoa.Cost.KernelConv`).

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
      (A B : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.convTy fuel S Φ Γ A B = Feijoa.Kernel.convTyWith true fuel S Φ Γ A B :=
  @Feijoa.Kernel.convTy_eq

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
      (t u : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
      Feijoa.Kernel.convTm fuel S Φ Γ t u A = Feijoa.Kernel.convTmWith true fuel S Φ Γ t u A :=
  @Feijoa.Kernel.convTm_eq

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
      (t u : Feijoa.Syntax.Tm d n),
      Feijoa.Kernel.convNeut fuel S Φ Γ t u = Feijoa.Kernel.convNeutWith true fuel S Φ Γ t u :=
  @Feijoa.Kernel.convNeut_eq

example :
    ∀ (vs : List (Nat × Nat)), (Feijoa.Syntax.Lvl.varsSuccM (m := Feijoa.Cost) vs).cost = vs.length + 1 :=
  @Feijoa.Syntax.Lvl.varsSuccM_cost

example :
    ∀ (vs : List (Nat × Nat)),
      (Feijoa.Syntax.Lvl.varsSuccM (m := Feijoa.Cost) vs).val = vs.map fun ik => (ik.1, ik.2 + 1) :=
  @Feijoa.Syntax.Lvl.varsSuccM_val

example :
    ∀ (vs : List (Nat × Nat)), (Feijoa.Syntax.Lvl.floorVarsM (m := Feijoa.Cost) vs).cost = vs.length + 1 :=
  @Feijoa.Syntax.Lvl.floorVarsM_cost

example :
    ∀ (vs : List (Nat × Nat)),
      (Feijoa.Syntax.Lvl.floorVarsM (m := Feijoa.Cost) vs).val = Feijoa.Syntax.Lvl.floorVars vs :=
  @Feijoa.Syntax.Lvl.floorVarsM_val

example :
    ∀ (l : Feijoa.Syntax.Lvl), (Feijoa.Syntax.Lvl.nfM (m := Feijoa.Cost) l).val = l.nf :=
  @Feijoa.Syntax.Lvl.nfM_val

example :
    ∀ (l : Feijoa.Syntax.Lvl), (Feijoa.Syntax.Lvl.nfM (m := Feijoa.Cost) l).cost ≤ l.nodes * l.nodes + l.nodes :=
  @Feijoa.Syntax.Lvl.nfM_cost_le

example :
    ∀ (a b : Feijoa.Syntax.Lvl), (Feijoa.Syntax.Lvl.leDecM (m := Feijoa.Cost) a b).val = Feijoa.Syntax.Lvl.leDec a b :=
  @Feijoa.Syntax.Lvl.leDecM_val

example :
    ∀ (a b : Feijoa.Syntax.Lvl), (Feijoa.Syntax.Lvl.leDecM (m := Feijoa.Cost) a b).cost ≤
      (a.nodes * a.nodes + a.nodes) + (b.nodes * b.nodes + b.nodes) + b.nodes +
        (a.nodes + 1) * (b.nodes + 2) + 2 :=
  @Feijoa.Syntax.Lvl.leDecM_cost_le

example :
    ∀ (a b : Feijoa.Syntax.Lvl), (Feijoa.Syntax.Lvl.eqDecM (m := Feijoa.Cost) a b).val = Feijoa.Syntax.Lvl.eqDec a b :=
  @Feijoa.Syntax.Lvl.eqDecM_val

example :
    ∀ (a b : Feijoa.Syntax.Lvl), (Feijoa.Syntax.Lvl.eqDecM (m := Feijoa.Cost) a b).cost ≤
      1 + Feijoa.Syntax.Lvl.leDecBound a b + Feijoa.Syntax.Lvl.leDecBound b a :=
  @Feijoa.Syntax.Lvl.eqDecM_cost_le

example :
    ∀ (us vs : List Feijoa.Syntax.Lvl),
      (Feijoa.Syntax.Lvl.listEqDecM (m := Feijoa.Cost) us vs).val = Feijoa.Syntax.Lvl.listEqDec us vs :=
  @Feijoa.Syntax.Lvl.listEqDecM_val

example :
    ∀ (us vs : List Feijoa.Syntax.Lvl),
      (Feijoa.Syntax.Lvl.listEqDecM (m := Feijoa.Cost) us vs).cost ≤ Feijoa.Syntax.Lvl.listEqDecBound us vs :=
  @Feijoa.Syntax.Lvl.listEqDecM_cost_le

example :
    ∀ {k d : Nat} (s : Feijoa.Syntax.FastDSub k d) {n : Nat} (Γ : Feijoa.Syntax.Ctx d n),
      (Feijoa.Syntax.Ctx.dsubstFastM (m := Feijoa.Cost) s Γ).cost = n + 1 + Γ.weight :=
  @Feijoa.Syntax.Ctx.dsubstFastM_cost

example :
    ∀ {k d : Nat} (s : Feijoa.Syntax.FastDSub k d) {n : Nat} (Γ : Feijoa.Syntax.Ctx d n),
      (Feijoa.Syntax.Ctx.dsubstFastM (m := Feijoa.Cost) s Γ).val = Γ.dsubstFast s :=
  @Feijoa.Syntax.Ctx.dsubstFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d (n + 1)),
      (A.listMotiveFastM (m := Feijoa.Cost)).cost = A.size + A.cofSize :=
  @Feijoa.Syntax.Ty.listMotiveFastM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d (n + 1)),
      (A.listMotiveFastM (m := Feijoa.Cost)).val = A.listMotiveFast :=
  @Feijoa.Syntax.Ty.listMotiveFastM_val

example :
    ∀ {d n : Nat} (a : Feijoa.Syntax.Tm d n),
      (a.reflIdFastM (m := Feijoa.Cost)).cost = 1 + (a.size + a.cofSize) :=
  @Feijoa.Syntax.Tm.reflIdFastM_cost

example :
    ∀ {d n : Nat} (a : Feijoa.Syntax.Tm d n), (a.reflIdFastM (m := Feijoa.Cost)).val = a.reflIdFast :=
  @Feijoa.Syntax.Tm.reflIdFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n) (C : Feijoa.Syntax.Ty d (n + 1)),
      (Feijoa.Syntax.truncSqTyFastM (m := Feijoa.Cost) A C).val = Feijoa.Syntax.truncSqTyFast A C :=
  @Feijoa.Syntax.truncSqTyFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n) (R : Feijoa.Syntax.Ty d (n + 2)) (C : Feijoa.Syntax.Ty d (n + 1))
      (f : Feijoa.Syntax.Tm d (n + 1)),
      (Feijoa.Syntax.quotEqTyFastM (m := Feijoa.Cost) A R C f).val = Feijoa.Syntax.quotEqTyFast A R C f :=
  @Feijoa.Syntax.quotEqTyFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n) (R : Feijoa.Syntax.Ty d (n + 2)) (C : Feijoa.Syntax.Ty d (n + 1)),
      (Feijoa.Syntax.quotSetTyFastM (m := Feijoa.Cost) A R C).val = Feijoa.Syntax.quotSetTyFast A R C :=
  @Feijoa.Syntax.quotSetTyFastM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n) (C : Feijoa.Syntax.Ty d (n + 1)),
      (Feijoa.Syntax.truncSqTyFastM (m := Feijoa.Cost) A C).cost ≤
        1 + (A.size + A.cofSize) + 4 * (C.size + C.cofSize) + 4 * C.size :=
  @Feijoa.Syntax.truncSqTyFastM_cost_le

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n) (R : Feijoa.Syntax.Ty d (n + 2)) (C : Feijoa.Syntax.Ty d (n + 1))
      (f : Feijoa.Syntax.Tm d (n + 1)),
      (Feijoa.Syntax.quotEqTyFastM (m := Feijoa.Cost) A R C f).cost ≤
        1 + (A.size + A.cofSize) + (C.size + C.cofSize) + 5 * C.size + 4 * f.size :=
  @Feijoa.Syntax.quotEqTyFastM_cost_le

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n) (R : Feijoa.Syntax.Ty d (n + 2)) (C : Feijoa.Syntax.Ty d (n + 1)),
      (Feijoa.Syntax.quotSetTyFastM (m := Feijoa.Cost) A R C).cost ≤
        1 + 4 * (A.size + A.cofSize + R.size + R.cofSize + 1) + 2 * (C.size + C.cofSize) +
          16 * C.size :=
  @Feijoa.Syntax.quotSetTyFastM_cost_le

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n), (Feijoa.Kernel.hasLitArgM (m := Feijoa.Cost) t).val = Feijoa.Kernel.hasLitArg t :=
  @Feijoa.Kernel.hasLitArgM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n), (Feijoa.Kernel.hasLitArgM (m := Feijoa.Cost) t).cost ≤ t.size :=
  @Feijoa.Kernel.hasLitArgM_cost_le

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n) (j : Nat),
      (Feijoa.Kernel.peelSuccM (m := Feijoa.Cost) j t).val = Feijoa.Kernel.peelSucc j t :=
  @Feijoa.Kernel.peelSuccM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n) (j : Nat), (Feijoa.Kernel.peelSuccM (m := Feijoa.Cost) j t).cost ≤ t.size :=
  @Feijoa.Kernel.peelSuccM_cost_le

example :
    ∀ {d n : Nat} {evM : Nat → Feijoa.Syntax.Tm d n → Feijoa.Cost Feijoa.Kernel.LitResult}
      {ev : Nat → Feijoa.Syntax.Tm d n → Feijoa.Kernel.LitResult}, (∀ b t, (evM b t).val = ev b t) →
      ∀ (z : Feijoa.Syntax.Tm d n) (s : Feijoa.Syntax.Tm d (n + 2)) (cnt b : Nat),
      (Feijoa.Kernel.litRecM evM z s cnt b).val = Feijoa.Kernel.litRec ev z s cnt b :=
  @Feijoa.Kernel.litRecM_val

example :
    ∀ {d n : Nat} (head : Feijoa.Syntax.Tm d n) (args : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Kernel.applyBetaSpineM (m := Feijoa.Cost) head args).val = Feijoa.Kernel.applyBetaSpine head args :=
  @Feijoa.Kernel.applyBetaSpineM_val

example :
    ∀ {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (t : Feijoa.Syntax.Tm d n),
      (Feijoa.Kernel.stripLazyHeadM (m := Feijoa.Cost) Φ t).val = Feijoa.Kernel.stripLazyHead Φ t :=
  @Feijoa.Kernel.stripLazyHeadM_val

example :
    ∀ (S : Feijoa.Syntax.Sig) {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      (Feijoa.Kernel.unfoldConstHeadOnceM (m := Feijoa.Cost) S t).val = Feijoa.Kernel.unfoldConstHeadOnce S t :=
  @Feijoa.Kernel.unfoldConstHeadOnceM_val

example :
    ∀ {d n : Nat} (t u : Feijoa.Syntax.Tm d n),
      (Feijoa.Kernel.sameFastHeadM (m := Feijoa.Cost) t u).val = Feijoa.Kernel.sameFastHead t u :=
  @Feijoa.Kernel.sameFastHeadM_val

example :
    ∀ {α : Type} (f : α → Feijoa.Cost (Feijoa.Kernel.CheckOutcome Bool)) (l : List α),
      (Feijoa.Kernel.convBranchesM l f).val = Feijoa.Kernel.convBranches l (fun x => (f x).val) :=
  @Feijoa.Kernel.convBranchesM_val

-- Issue #342: conversion on equal inputs stops at the counted comparison
-- (`Feijoa.Cost.ConvRefl`), and kernel-checked counts of the D18 family at fixed sizes
-- (`Feijoa.Cost.ConvD18`).

example :
    ∀ (tryFast : Bool) (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
      (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) tryFast (fuel + 1) S Φ Γ t t A).val = .ok true ∧
        (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) tryFast (fuel + 1) S Φ Γ t t A).cost ≤
          1 + (t.size + t.cofSize + t.lvlSize) :=
  @Feijoa.Kernel.convTmWithM_refl_cost

example :
    ∀ (tryFast : Bool) (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (Φ : Feijoa.Syntax.FaceCtx d)
      (Γ : Feijoa.Syntax.Ctx d n) (A : Feijoa.Syntax.Ty d n),
      (Feijoa.Kernel.convTyWithM (m := Feijoa.Cost) tryFast (fuel + 1) S Φ Γ A A).val = .ok true ∧
        (Feijoa.Kernel.convTyWithM (m := Feijoa.Cost) tryFast (fuel + 1) S Φ Γ A A).cost ≤
          1 + (A.size + A.cofSize + A.lvlSize) :=
  @Feijoa.Kernel.convTyWithM_refl_cost

example :
    (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 0 .zero) (Feijoa.Kernel.d18Wrap 0 (.succ .zero)) .nat).val = .ok false ∧
      (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 0 .zero) (Feijoa.Kernel.d18Wrap 0 (.succ .zero)) .nat).cost = 19 :=
  @Feijoa.Kernel.convTmWithM_d18_0

example :
    (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 3 .zero) (Feijoa.Kernel.d18Wrap 3 (.succ .zero)) .nat).val = .ok false ∧
      (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 3 .zero) (Feijoa.Kernel.d18Wrap 3 (.succ .zero)) .nat).cost = 599 :=
  @Feijoa.Kernel.convTmWithM_d18_3

example :
    (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 6 .zero) (Feijoa.Kernel.d18Wrap 6 (.succ .zero)) .nat).val = .ok false ∧
      (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 6 .zero) (Feijoa.Kernel.d18Wrap 6 (.succ .zero)) .nat).cost = 2322 :=
  @Feijoa.Kernel.convTmWithM_d18_6

example :
    (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 12 .zero) (Feijoa.Kernel.d18Wrap 12 (.succ .zero)) .nat).val = .ok false ∧
      (Feijoa.Kernel.convTmWithM (m := Feijoa.Cost) true 1024 Feijoa.Kernel.d18Sig [] .nil
        (Feijoa.Kernel.d18Wrap 12 .zero) (Feijoa.Kernel.d18Wrap 12 (.succ .zero)) .nat).cost = 10925 :=
  @Feijoa.Kernel.convTmWithM_d18_12

-- Issue #124 (row 2): counted sources of the reducer's other helpers (`Feijoa.Cost.ExtractReduce`).

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm 0 0),
      (t.closedShiftFastM (m := Feijoa.Cost) (d := d) (n := n)).cost ≤ t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.closedShiftFastM_cost_le

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm 0 0),
      (t.closedShiftFastM (m := Feijoa.Cost) (d := d) (n := n)).val = t.closedShiftFast :=
  @Feijoa.Syntax.Tm.closedShiftFastM_val

example :
    ∀ (S : Feijoa.Syntax.Sig) (c : Feijoa.Syntax.DeclId), (S.lookupM (m := Feijoa.Cost) c).cost = 1 :=
  @Feijoa.Syntax.Sig.lookupM_cost

example :
    ∀ (S : Feijoa.Syntax.Sig) (c : Feijoa.Syntax.DeclId), (S.lookupM (m := Feijoa.Cost) c).val = S.lookup c :=
  @Feijoa.Syntax.Sig.lookupM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n) (acc : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Syntax.peelAppsM (m := Feijoa.Cost) t acc).cost + acc.length =
        (Feijoa.Syntax.peelApps t acc).2.length + 1 :=
  @Feijoa.Syntax.peelAppsM_cost

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d n) (acc : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Syntax.peelAppsM (m := Feijoa.Cost) t acc).val = Feijoa.Syntax.peelApps t acc :=
  @Feijoa.Syntax.peelAppsM_val

example :
    ∀ {d n : Nat} (head : Feijoa.Syntax.Tm d n) (us : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Syntax.mkAppsM (m := Feijoa.Cost) head us).cost = us.length + 1 :=
  @Feijoa.Syntax.mkAppsM_cost

example :
    ∀ {d n : Nat} (head : Feijoa.Syntax.Tm d n) (us : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Syntax.mkAppsM (m := Feijoa.Cost) head us).val = Feijoa.Syntax.mkApps head us :=
  @Feijoa.Syntax.mkAppsM_val

example :
    ∀ {d n k : Nat} (body : Feijoa.Syntax.Tm d (n + k)) (acc : Array (Feijoa.Syntax.Tm d n))
      (hlen : acc.size = k) (us : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Syntax.betaSpineStepM (m := Feijoa.Cost) body acc hlen us).cost ≤
        us.length + 1 + body.size * ((acc.toList.map fun u => u.size + u.cofSize).sum +
          (us.map fun u => u.size + u.cofSize).sum + 1) :=
  @Feijoa.Syntax.betaSpineStepM_cost_le

example :
    ∀ {d n k : Nat} (body : Feijoa.Syntax.Tm d (n + k)) (acc : Array (Feijoa.Syntax.Tm d n))
      (hlen : acc.size = k) (us : List (Feijoa.Syntax.Tm d n)),
      (Feijoa.Syntax.betaSpineStepM (m := Feijoa.Cost) body acc hlen us).val =
        Feijoa.Syntax.betaSpineStep body acc hlen us :=
  @Feijoa.Syntax.betaSpineStepM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d (n + 1)) (u : Feijoa.Syntax.Tm d n),
      (t.tsubst1FastM (m := Feijoa.Cost) u).cost ≤ t.size * (u.size + u.cofSize + 1) :=
  @Feijoa.Syntax.Tm.tsubst1FastM_cost_le

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d (n + 1)) (u : Feijoa.Syntax.Tm d n),
      (t.tsubst1FastM (m := Feijoa.Cost) u).val = t.tsubst1Fast u :=
  @Feijoa.Syntax.Tm.tsubst1FastM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d (n + 2)) (u1 u0 : Feijoa.Syntax.Tm d n),
      (t.tsubst2FastM (m := Feijoa.Cost) u1 u0).cost ≤
        t.size * ((u1.size + u1.cofSize) + (u0.size + u0.cofSize) + 1) :=
  @Feijoa.Syntax.Tm.tsubst2FastM_cost_le

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d (n + 2)) (u1 u0 : Feijoa.Syntax.Tm d n),
      (t.tsubst2FastM (m := Feijoa.Cost) u1 u0).val = t.tsubst2Fast u1 u0 :=
  @Feijoa.Syntax.Tm.tsubst2FastM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d (n + 3)) (u2 u1 u0 : Feijoa.Syntax.Tm d n),
      (t.tsubst3FastM (m := Feijoa.Cost) u2 u1 u0).cost ≤
        t.size * ((u2.size + u2.cofSize) + (u1.size + u1.cofSize) + (u0.size + u0.cofSize) + 1) :=
  @Feijoa.Syntax.Tm.tsubst3FastM_cost_le

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm d (n + 3)) (u2 u1 u0 : Feijoa.Syntax.Tm d n),
      (t.tsubst3FastM (m := Feijoa.Cost) u2 u1 u0).val = t.tsubst3Fast u2 u1 u0 :=
  @Feijoa.Syntax.Tm.tsubst3FastM_val

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm (d + 1) n) (r : Feijoa.Syntax.Dim d),
      (t.dsubst1FastM (m := Feijoa.Cost) r).cost = t.size + t.cofSize :=
  @Feijoa.Syntax.Tm.dsubst1FastM_cost

example :
    ∀ {d n : Nat} (t : Feijoa.Syntax.Tm (d + 1) n) (r : Feijoa.Syntax.Dim d),
      (t.dsubst1FastM (m := Feijoa.Cost) r).val = t.dsubst1Fast r :=
  @Feijoa.Syntax.Tm.dsubst1FastM_val

-- Issue #124 (row 2): level instantiation and the `unglue` check's structural equality, whose `Id`
-- runs production's `extWhnfTm` calls (`Feijoa.Cost.TermEq`).

example :
    ∀ {d n : Nat} (ls : List Feijoa.Syntax.Lvl) (t : Feijoa.Syntax.Tm d n), t.lsubstFast ls = t.lsubst ls :=
  @Feijoa.Syntax.Tm.lsubstFast_eq

example :
    ∀ {d n : Nat} (ls : List Feijoa.Syntax.Lvl) (A : Feijoa.Syntax.Ty d n),
      (A.lsubstM (m := Feijoa.Cost) ls).cost ≤ (A.size + A.lvlSize) * (ls.length + 2) :=
  @Feijoa.Syntax.Ty.lsubstM_cost_le

example :
    ∀ {d n : Nat} (ls : List Feijoa.Syntax.Lvl) (t : Feijoa.Syntax.Tm d n),
      (t.lsubstM (m := Feijoa.Cost) ls).cost ≤ (t.size + t.lvlSize) * (ls.length + 2) :=
  @Feijoa.Syntax.Tm.lsubstM_cost_le

example :
    ∀ {d n : Nat} (ls : List Feijoa.Syntax.Lvl) (A : Feijoa.Syntax.Ty d n),
      (A.lsubstM (m := Feijoa.Cost) ls).val = A.lsubst ls :=
  @Feijoa.Syntax.Ty.lsubstM_val

example :
    ∀ {d n : Nat} (ls : List Feijoa.Syntax.Lvl) (t : Feijoa.Syntax.Tm d n),
      (t.lsubstM (m := Feijoa.Cost) ls).val = t.lsubst ls :=
  @Feijoa.Syntax.Tm.lsubstM_val

example : ∀ {d : Nat} (a b : Feijoa.Syntax.Cof d), a.beqFast b = decide (a = b) :=
  @Feijoa.Syntax.Cof.beqFast_eq

example : ∀ {d n : Nat} (A B : Feijoa.Syntax.Ty d n), A.beqFast B = decide (A = B) :=
  @Feijoa.Syntax.Ty.beqFast_eq

example : ∀ {d n : Nat} (a b : Feijoa.Syntax.Tm d n), a.beqFast b = decide (a = b) :=
  @Feijoa.Syntax.Tm.beqFast_eq

example : ∀ {d : Nat} (a b : Feijoa.Syntax.Cof d), (a.beqM (m := Feijoa.Cost) b).cost ≤ a.size :=
  @Feijoa.Syntax.Cof.beqM_cost_le

example :
    ∀ {d n : Nat} (A B : Feijoa.Syntax.Ty d n),
      (A.beqM (m := Feijoa.Cost) B).cost ≤ A.size + A.cofSize + A.lvlSize :=
  @Feijoa.Syntax.Ty.beqM_cost_le

example :
    ∀ {d n : Nat} (a b : Feijoa.Syntax.Tm d n),
      (a.beqM (m := Feijoa.Cost) b).cost ≤ a.size + a.cofSize + a.lvlSize :=
  @Feijoa.Syntax.Tm.beqM_cost_le

example : ∀ {d : Nat} (a b : Feijoa.Syntax.Cof d), (a.beqM (m := Feijoa.Cost) b).val = decide (a = b) :=
  @Feijoa.Syntax.Cof.beqM_val

example :
    ∀ {d n : Nat} (A B : Feijoa.Syntax.Ty d n), (A.beqM (m := Feijoa.Cost) B).val = decide (A = B) :=
  @Feijoa.Syntax.Ty.beqM_val

example :
    ∀ {d n : Nat} (a b : Feijoa.Syntax.Tm d n), (a.beqM (m := Feijoa.Cost) b).val = decide (a = b) :=
  @Feijoa.Syntax.Tm.beqM_val

-- Issue #124 (row 2): the reducer itself. Production runs `extWhnfTmM`/`extNormTyM` in `Id`
-- (`extWhnfTmFast`, `extNormTyFast`), which equal the definitions the soundness proofs use; the
-- `Cost` run returns the same value (`Feijoa.Extract.Reduce.Run`, `Feijoa.Cost.ExtractWhnf`).

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      Feijoa.Extract.extWhnfTmFast fuel S t = Feijoa.Extract.extWhnfTm fuel S t :=
  @Feijoa.Extract.extWhnfTmFast_eq

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      Feijoa.Extract.extNormTyFast fuel S A = Feijoa.Extract.extNormTy fuel S A :=
  @Feijoa.Extract.extNormTyFast_eq

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      (Feijoa.Extract.extWhnfTyM (m := Feijoa.Cost) fuel S A).val =
        Feijoa.Extract.extWhnfTy fuel S A :=
  @Feijoa.Extract.extWhnfTyM_val

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (t : Feijoa.Syntax.Tm d n),
      (Feijoa.Extract.extWhnfTmM (m := Feijoa.Cost) fuel S t).val =
        Feijoa.Extract.extWhnfTm fuel S t :=
  @Feijoa.Extract.extWhnfTmM_val

example :
    ∀ (fuel : Nat) (S : Feijoa.Syntax.Sig) {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      (Feijoa.Extract.extNormTyM (m := Feijoa.Cost) fuel S A).val =
        Feijoa.Extract.extNormTy fuel S A :=
  @Feijoa.Extract.extNormTyM_val

example :
    ∀ (ls : List Feijoa.Syntax.Lvl) (k : Nat),
      (Feijoa.Syntax.Lvl.listLenEqM (m := Feijoa.Cost) ls k).val = decide (ls.length = k) :=
  @Feijoa.Syntax.Lvl.listLenEqM_val

example :
    ∀ (ls : List Feijoa.Syntax.Lvl) (k : Nat),
      (Feijoa.Syntax.Lvl.listLenEqM (m := Feijoa.Cost) ls k).cost = min ls.length k + 1 :=
  @Feijoa.Syntax.Lvl.listLenEqM_cost

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n),
      (A.isF2SkeletonM (m := Feijoa.Cost)).val = A.isF2Skeleton :=
  @Feijoa.Syntax.Ty.isF2SkeletonM_val

example :
    ∀ {d n : Nat} (A : Feijoa.Syntax.Ty d n), (A.isF2SkeletonM (m := Feijoa.Cost)).cost ≤ A.size :=
  @Feijoa.Syntax.Ty.isF2SkeletonM_cost_le

-- Issue #124 (row 2): the HIT and cubical reducts' counted sources (`Feijoa.Cost.Reducts`) and the
-- `Cof` shorthands they call. A reduct that only shifts and substitutes dimensions takes exactly one
-- step plus `size + cofSize` per pass; one that substitutes a term into a motive takes at most a
-- linear part plus `size` of the motive times a linear bound on the substituted terms. Each
-- computes production's reduct.
section ReductCounts
open Feijoa.Syntax

example :
    ∀ {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (fhcomFillFastM (m := Cost) A r φ t b).cost =
      1 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) :=
  @Feijoa.Syntax.fhcomFillFastM_cost

example :
    ∀ {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (fhcomFillFastM (m := Cost) A r φ t b).val = fhcomFillFast A r φ t b :=
  @Feijoa.Syntax.fhcomFillFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (fhcomFillFast A r φ t b).size + (fhcomFillFast A r φ t b).cofSize =
      1 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) :=
  @Feijoa.Syntax.fhcomFillFast_weight

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n),
    (coeQuotEqRLineFastM (m := Cost) A R r a0 a1).val = coeQuotEqRLineFast A R r a0 a1 :=
  @Feijoa.Syntax.coeQuotEqRLineFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n),
    (coeQuotEqRLineFastM (m := Cost) A R r a0 a1).cost ≤
      1 + (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) +
        R.size * (2 * (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + 7) :=
  @Feijoa.Syntax.coeQuotEqRLineFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comPiReductFastM (m := Cost) A B r r' φ t b).val = comPiReductFast A B r r' φ t b :=
  @Feijoa.Syntax.comPiReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comPiReductFastM (m := Cost) A B r r' φ t b).cost ≤
      1 + 3 * (A.size + A.cofSize) + (t.size + t.cofSize) + (b.size + b.cofSize) +
        B.size * (A.size + A.cofSize + 5) :=
  @Feijoa.Syntax.comPiReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comSigmaReductFastM (m := Cost) A B r r' φ t b).val = comSigmaReductFast A B r r' φ t b :=
  @Feijoa.Syntax.comSigmaReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comSigmaReductFastM (m := Cost) A B r r' φ t b).cost ≤
      1 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) +
        B.size * ((A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) + 4) :=
  @Feijoa.Syntax.comSigmaReductFastM_cost_le

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (s1RecFhcomReductFastM (m := Cost) C b l r r' φ t a).val = s1RecFhcomReductFast C b l r r' φ t a :=
  @Feijoa.Syntax.s1RecFhcomReductFastM_val

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (s1RecFhcomReductFastM (m := Cost) C b l r r' φ t a).cost ≤
      3 + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (b.size + b.cofSize) + (l.size + l.cofSize) +
        C.size * (φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) :=
  @Feijoa.Syntax.s1RecFhcomReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (suspRecFhcomReductFastM (m := Cost) A C nTerm sTerm m r r' φ t a).val = suspRecFhcomReductFast A C nTerm sTerm m r r' φ t a :=
  @Feijoa.Syntax.suspRecFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (suspRecFhcomReductFastM (m := Cost) A C nTerm sTerm m r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (nTerm.size + nTerm.cofSize) + (sTerm.size + sTerm.cofSize) + (m.size + m.cofSize) +
        C.size * ((A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) :=
  @Feijoa.Syntax.suspRecFhcomReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comSuspReductFastM (m := Cost) A r r' φ u b).val = comSuspReductFast A r r' φ u b :=
  @Feijoa.Syntax.comSuspReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comSuspReductFastM (m := Cost) A r r' φ u b).cost = 1 + 2 * (A.size + A.cofSize) :=
  @Feijoa.Syntax.comSuspReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeSuspFhcomReductFastM (m := Cost) A r r' s s' ψ v c).val = coeSuspFhcomReductFast A r r' s s' ψ v c :=
  @Feijoa.Syntax.coeSuspFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeSuspFhcomReductFastM (m := Cost) A r r' s s' ψ v c).cost = 1 + 2 * (A.size + A.cofSize) :=
  @Feijoa.Syntax.coeSuspFhcomReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (truncRecFhcomReductFastM (m := Cost) A C f sq r r' φ t a).val = truncRecFhcomReductFast A C f sq r r' φ t a :=
  @Feijoa.Syntax.truncRecFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (truncRecFhcomReductFastM (m := Cost) A C f sq r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (sq.size + sq.cofSize) +
        C.size * ((A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) :=
  @Feijoa.Syntax.truncRecFhcomReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comTruncReductFastM (m := Cost) A r r' φ u b).val = comTruncReductFast A r r' φ u b :=
  @Feijoa.Syntax.comTruncReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comTruncReductFastM (m := Cost) A r r' φ u b).cost = 1 + 2 * (A.size + A.cofSize) :=
  @Feijoa.Syntax.comTruncReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeTruncFhcomReductFastM (m := Cost) A r r' s s' ψ v c).val = coeTruncFhcomReductFast A r r' s s' ψ v c :=
  @Feijoa.Syntax.coeTruncFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeTruncFhcomReductFastM (m := Cost) A r r' s s' ψ v c).cost = 1 + 2 * (A.size + A.cofSize) :=
  @Feijoa.Syntax.coeTruncFhcomReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comIdReductFastM (m := Cost) A a0 a1 r r' φ u b).val = comIdReductFast A a0 a1 r r' φ u b :=
  @Feijoa.Syntax.comIdReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comIdReductFastM (m := Cost) A a0 a1 r r' φ u b).cost = 1 + 2 * ((A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize)) :=
  @Feijoa.Syntax.comIdReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n),
    (coeIdIdInReductFastM (m := Cost) A a0 a1 r r' φ p).val = coeIdIdInReductFast A a0 a1 r r' φ p :=
  @Feijoa.Syntax.coeIdIdInReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n),
    (coeIdIdInReductFastM (m := Cost) A a0 a1 r r' φ p).cost = 1 + (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + (p.size + p.cofSize) :=
  @Feijoa.Syntax.coeIdIdInReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeIdFhcomReductFastM (m := Cost) A a0 a1 r r' s s' ψ v c).val = coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c :=
  @Feijoa.Syntax.coeIdFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeIdFhcomReductFastM (m := Cost) A a0 a1 r r' s s' ψ v c).cost = 1 + 2 * ((A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize)) :=
  @Feijoa.Syntax.coeIdFhcomReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n),
    (idRecIdInReductFastM (m := Cost) A a0 C dTerm φ p).val = idRecIdInReductFast A a0 C dTerm φ p :=
  @Feijoa.Syntax.idRecIdInReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n),
    (idRecIdInReductFastM (m := Cost) A a0 C dTerm φ p).cost ≤
      16 + 5 * φ.size + 4 * (A.size + A.cofSize) + 5 * (a0.size + a0.cofSize) + 4 * (p.size + p.cofSize) + (C.size + C.cofSize) + (dTerm.size + dTerm.cofSize) +
        C.size * (2 * (A.size + A.cofSize) + 4 * (a0.size + a0.cofSize) + 2 * (p.size + p.cofSize) + 5 * φ.size + 25) :=
  @Feijoa.Syntax.idRecIdInReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (idRecFhcomReductFastM (m := Cost) A a0 a1 C dTerm r r' φ t a).val = idRecFhcomReductFast A a0 a1 C dTerm r r' φ t a :=
  @Feijoa.Syntax.idRecFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (idRecFhcomReductFastM (m := Cost) A a0 a1 C dTerm r r' φ t a).cost ≤
      3 + 2 * (A.size + A.cofSize) + 2 * (a0.size + a0.cofSize) + 2 * (a1.size + a1.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (dTerm.size + dTerm.cofSize) +
        C.size * ((A.size + A.cofSize) + (a0.size + a0.cofSize) + 2 * (a1.size + a1.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) :=
  @Feijoa.Syntax.idRecFhcomReductFastM_cost_le

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d),
    (quotRecTruncReductFastM (m := Cost) C f eq tr x y p q r s).val = quotRecTruncReductFast C f eq tr x y p q r s :=
  @Feijoa.Syntax.quotRecTruncReductFastM_val

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d),
    (quotRecTruncReductFastM (m := Cost) C f eq tr x y p q r s).cost = 1 + (C.size + C.cofSize) + (f.size + f.cofSize) + (eq.size + eq.cofSize) + (tr.size + tr.cofSize) + (p.size + p.cofSize) + (q.size + q.cofSize) :=
  @Feijoa.Syntax.quotRecTruncReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (quotRecFhcomReductFastM (m := Cost) A R C f eq tr r r' φ t a).val = quotRecFhcomReductFast A R C f eq tr r r' φ t a :=
  @Feijoa.Syntax.quotRecFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (quotRecFhcomReductFastM (m := Cost) A R C f eq tr r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + (R.size + R.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (eq.size + eq.cofSize) + (tr.size + tr.cofSize) +
        C.size * ((A.size + A.cofSize) + (R.size + R.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) :=
  @Feijoa.Syntax.quotRecFhcomReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d),
    (coeQuotEqReductFastM (m := Cost) A R r r' a0 a1 rel s).val = coeQuotEqReductFast A R r r' a0 a1 rel s :=
  @Feijoa.Syntax.coeQuotEqReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d),
    (coeQuotEqReductFastM (m := Cost) A R r r' a0 a1 rel s).cost ≤
      2 + (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) +
        R.size * (2 * (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + 7) :=
  @Feijoa.Syntax.coeQuotEqReductFastM_cost_le

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d),
    (coeQuotTruncReductFastM (m := Cost) A R t0 t1 x y p q r s).val = coeQuotTruncReductFast A R t0 t1 x y p q r s :=
  @Feijoa.Syntax.coeQuotTruncReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d),
    (coeQuotTruncReductFastM (m := Cost) A R t0 t1 x y p q r s).cost = 1 + (A.size + A.cofSize) + (R.size + R.cofSize) + (p.size + p.cofSize) + (q.size + q.cofSize) :=
  @Feijoa.Syntax.coeQuotTruncReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comQuotReductFastM (m := Cost) A R r r' φ u b).val = comQuotReductFast A R r r' φ u b :=
  @Feijoa.Syntax.comQuotReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comQuotReductFastM (m := Cost) A R r r' φ u b).cost = 1 + 2 * ((A.size + A.cofSize) + (R.size + R.cofSize)) :=
  @Feijoa.Syntax.comQuotReductFastM_cost

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeQuotFhcomReductFastM (m := Cost) A R r r' s s' ψ v c).val = coeQuotFhcomReductFast A R r r' s s' ψ v c :=
  @Feijoa.Syntax.coeQuotFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coeQuotFhcomReductFastM (m := Cost) A R r r' s s' ψ v c).cost = 1 + 2 * ((A.size + A.cofSize) + (R.size + R.cofSize)) :=
  @Feijoa.Syntax.coeQuotFhcomReductFastM_cost

example :
    ∀ {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (pushoutRecFhcomReductFastM (m := Cost) A B C f g M fl fr fg r r' φ t a).val = pushoutRecFhcomReductFast A B C f g M fl fr fg r r' φ t a :=
  @Feijoa.Syntax.pushoutRecFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
    (pushoutRecFhcomReductFastM (m := Cost) A B C f g M fl fr fg r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (M.size + M.cofSize) + (fl.size + fl.cofSize) + (fr.size + fr.cofSize) + (fg.size + fg.cofSize) +
        M.size * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) :=
  @Feijoa.Syntax.pushoutRecFhcomReductFastM_cost_le

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d),
    (coePushoutGlueReductFastM (m := Cost) A B C f g r r' c s).val = coePushoutGlueReductFast A B C f g r r' c s :=
  @Feijoa.Syntax.coePushoutGlueReductFastM_val

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d),
    (coePushoutGlueReductFastM (m := Cost) A B C f g r r' c s).cost = 1 + 2 * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize)) + (f.size + f.cofSize) + (g.size + g.cofSize) + (c.size + c.cofSize) :=
  @Feijoa.Syntax.coePushoutGlueReductFastM_cost

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comPushoutReductFastM (m := Cost) A B C f g r r' φ u b).val = comPushoutReductFast A B C f g r r' φ u b :=
  @Feijoa.Syntax.comPushoutReductFastM_val

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
    (comPushoutReductFastM (m := Cost) A B C f g r r' φ u b).cost = 1 + 2 * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize)) :=
  @Feijoa.Syntax.comPushoutReductFastM_cost

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coePushoutFhcomReductFastM (m := Cost) A B C f g r r' s s' ψ v c).val = coePushoutFhcomReductFast A B C f g r r' s s' ψ v c :=
  @Feijoa.Syntax.coePushoutFhcomReductFastM_val

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
    (coePushoutFhcomReductFastM (m := Cost) A B C f g r r' s s' ψ v c).cost = 1 + 2 * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize)) :=
  @Feijoa.Syntax.coePushoutFhcomReductFastM_cost

example :
    ∀ {d : Nat} (a : Cof d), (a.dshiftFastM (m := Cost)).cost = a.size :=
  @Feijoa.Syntax.Cof.dshiftFastM_cost

example :
    ∀ {d : Nat} (a : Cof d), (a.dshiftFastM (m := Cost)).val = a.dshiftFast :=
  @Feijoa.Syntax.Cof.dshiftFastM_val

example :
    ∀ {d : Nat} (a : Cof (d + 1)) (r : Dim d), (a.dsubst1FastM (m := Cost) r).cost = a.size :=
  @Feijoa.Syntax.Cof.dsubst1FastM_cost

example :
    ∀ {d : Nat} (a : Cof (d + 1)) (r : Dim d),
      (a.dsubst1FastM (m := Cost) r).val = a.dsubst1Fast r :=
  @Feijoa.Syntax.Cof.dsubst1FastM_val

-- Issue #124 (row 2): the `Glue`/`U` reducts and the equivalence terms they build, as counted
-- sources. They substitute no term, so each count is exact and linear in the inputs'
-- `size + cofSize`; the `_weight` theorems give the size of a helper's result that a later pass walks.
example :
    ∀ {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (Tm.hcomFastM (m := Cost) A r r' φ t b).val = Tm.hcomFast A r r' φ t b :=
  @Feijoa.Syntax.Tm.hcomFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (Tm.hcomFastM (m := Cost) A r r' φ t b).cost = 1 + (A.size + A.cofSize) :=
  @Feijoa.Syntax.Tm.hcomFastM_cost

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn b : Tm d n),
    (hfiberFastM (m := Cost) A B fn b).val = hfiberFast A B fn b :=
  @Feijoa.Syntax.hfiberFastM_val

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn b : Tm d n),
    (hfiberFastM (m := Cost) A B fn b).cost =
      1 + 2 * (B.size + B.cofSize) + (fn.size + fn.cofSize) + (b.size + b.cofSize) :=
  @Feijoa.Syntax.hfiberFastM_cost

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn b : Tm d n),
    (hfiberFast A B fn b).size + (hfiberFast A B fn b).cofSize =
      4 + (A.size + A.cofSize) + (B.size + B.cofSize) + (fn.size + fn.cofSize) +
      (b.size + b.cofSize) :=
  @Feijoa.Syntax.hfiberFast_weight

example :
    ∀ {d n : Nat} (C : Ty d n),
    (isContrFastM (m := Cost) C).val = isContrFast C :=
  @Feijoa.Syntax.isContrFastM_val

example :
    ∀ {d n : Nat} (C : Ty d n),
    (isContrFastM (m := Cost) C).cost = 1 + 4 * (C.size + C.cofSize) :=
  @Feijoa.Syntax.isContrFastM_cost

example :
    ∀ {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n),
    (glueToFiberFastM (m := Cost) α f B g).val = glueToFiberFast α f B g :=
  @Feijoa.Syntax.glueToFiberFastM_val

example :
    ∀ {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n),
    (glueToFiberFastM (m := Cost) α f B g).cost =
      2 + α.size + (f.size + f.cofSize) + (B.size + B.cofSize) + (g.size + g.cofSize) :=
  @Feijoa.Syntax.glueToFiberFastM_cost

example :
    ∀ {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n),
    (glueToFiberFast α f B g).size + (glueToFiberFast α f B g).cofSize =
      3 + α.size + (f.size + f.cofSize) + (B.size + B.cofSize) + 2 * (g.size + g.cofSize) :=
  @Feijoa.Syntax.glueToFiberFast_weight

example :
    ∀ {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n),
    (contrExtendFastM (m := Cost) A contr β x).val = contrExtendFast A contr β x :=
  @Feijoa.Syntax.contrExtendFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n),
    (contrExtendFastM (m := Cost) A contr β x).cost =
      2 + (A.size + A.cofSize) + (contr.size + contr.cofSize) + (x.size + x.cofSize) :=
  @Feijoa.Syntax.contrExtendFastM_cost

example :
    ∀ {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n),
    (contrExtendFast A contr β x).size + (contrExtendFast A contr β x).cofSize =
      5 + (A.size + A.cofSize) + 2 * (contr.size + contr.cofSize) + β.size +
      (x.size + x.cofSize) :=
  @Feijoa.Syntax.contrExtendFast_weight

example :
    ∀ {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n) (h b : Tm d n) (β : Cof d) (g : Tm d n),
    (wglueFastM (m := Cost) α T f B h b β g).val = wglueFast α T f B h b β g :=
  @Feijoa.Syntax.wglueFastM_val

example :
    ∀ {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n) (h b : Tm d n) (β : Cof d) (g : Tm d n),
    (wglueFastM (m := Cost) α T f B h b β g).cost =
      3 + 2 * α.size + β.size + 2 * (B.size + B.cofSize) + (f.size + f.cofSize) +
      (h.size + h.cofSize) + (g.size + g.cofSize) :=
  @Feijoa.Syntax.wglueFastM_cost

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn : Tm d n),
    (isEquivTyFastM (m := Cost) A B fn).val = isEquivTyFast A B fn :=
  @Feijoa.Syntax.isEquivTyFastM_val

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn : Tm d n),
    (isEquivTyFastM (m := Cost) A B fn).cost =
      24 + 5 * (A.size + A.cofSize) + 7 * (B.size + B.cofSize) + 6 * (fn.size + fn.cofSize) :=
  @Feijoa.Syntax.isEquivTyFastM_cost

example :
    ∀ {d n : Nat} (A : Ty d n),
    (idEquivFastM (m := Cost) A).val = idEquivFast A :=
  @Feijoa.Syntax.idEquivFastM_val

example :
    ∀ {d n : Nat} (A : Ty d n),
    (idEquivFastM (m := Cost) A).cost = 22 + 10 * (A.size + A.cofSize) :=
  @Feijoa.Syntax.idEquivFastM_cost

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (icomGlueFastM (m := Cost) α T f B r r' c t b).val = icomGlueFast α T f B r r' c t b :=
  @Feijoa.Syntax.icomGlueFastM_val

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (icomGlueFastM (m := Cost) α T f B r r' c t b).cost =
      71 + 19 * α.size + 14 * c.size + 3 * (T.size + T.cofSize) + 24 * (f.size + f.cofSize) +
      29 * (B.size + B.cofSize) + 13 * (t.size + t.cofSize) + 12 * (b.size + b.cofSize) :=
  @Feijoa.Syntax.icomGlueFastM_cost

example :
    ∀ {d n : Nat} (A B : Ty d n),
    (equivTyFastM (m := Cost) A B).val = equivTyFast A B :=
  @Feijoa.Syntax.equivTyFastM_val

example :
    ∀ {d n : Nat} (A B : Ty d n),
    (equivTyFastM (m := Cost) A B).cost =
      31 + 6 * (A.size + A.cofSize) + 8 * (B.size + B.cofSize) :=
  @Feijoa.Syntax.equivTyFastM_cost

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comGlueReductFastM (m := Cost) α T f B r r' c t b).val =
      comGlueReductFast α T f B r r' c t b :=
  @Feijoa.Syntax.comGlueReductFastM_val

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comGlueReductFastM (m := Cost) α T f B r r' c t b).cost =
      140 + 47 * α.size + 41 * c.size + 17 * (T.size + T.cofSize) + 24 * (f.size + f.cofSize) +
      29 * (B.size + B.cofSize) + 27 * (t.size + t.cofSize) + 26 * (b.size + b.cofSize) :=
  @Feijoa.Syntax.comGlueReductFastM_cost

example :
    ∀ {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comUReductFastM (m := Cost) r r' α t b).val = comUReductFast r r' α t b :=
  @Feijoa.Syntax.comUReductFastM_val

example :
    ∀ {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
    (comUReductFastM (m := Cost) r r' α t b).cost =
      146 + 38 * (t.size + t.cofSize) + 10 * (b.size + b.cofSize) :=
  @Feijoa.Syntax.comUReductFastM_cost

end ReductCounts

-- Issue #124: `Span.nameEq` and `Span.modNameEq` monadic step bounds and value agreement.
example :
    ∀ (a b : Feijoa.Frontend.Name),
      (Feijoa.Frontend.nameEqM (m := Feijoa.Cost) a b).cost ≤ min a.length b.length + 1 ∧
        (Feijoa.Frontend.nameEqM (m := Feijoa.Cost) a a).cost = a.length + 1 :=
  @Feijoa.Frontend.nameEqM_cost

example :
    ∀ (a b : Feijoa.Frontend.Name),
      (Feijoa.Frontend.nameEqM (m := Feijoa.Cost) a b).val = Feijoa.Frontend.nameEq a b :=
  @Feijoa.Frontend.nameEqM_val

example :
    ∀ (a b : Feijoa.Frontend.ModName),
      (Feijoa.Frontend.modNameEqM (m := Feijoa.Cost) a b).cost ≤
          min (a.foldr (fun n acc => n.length + 2 + acc) 1)
              (b.foldr (fun n acc => n.length + 2 + acc) 1) ∧
        (Feijoa.Frontend.modNameEqM (m := Feijoa.Cost) a a).cost =
          a.foldr (fun n acc => n.length + 2 + acc) 1 :=
  @Feijoa.Frontend.modNameEqM_cost

example :
    ∀ (a b : Feijoa.Frontend.ModName),
      (Feijoa.Frontend.modNameEqM (m := Feijoa.Cost) a b).val = Feijoa.Frontend.modNameEq a b :=
  @Feijoa.Frontend.modNameEqM_val

-- Issue #124: `Validate.checkV2AppSpine` and shared `V2` spine helpers monadic step bounds and value agreement.
example :
    ∀ (e : Feijoa.Frontend.V2.V2Expr),
      (Feijoa.Frontend.V2.collectV2AppM (m := Feijoa.Cost) e).cost =
        Feijoa.Frontend.V2.v2AppDepth e + 1 :=
  @Feijoa.Frontend.V2.collectV2AppM_cost

example :
    ∀ (e : Feijoa.Frontend.V2.V2Expr),
      (Feijoa.Frontend.V2.collectV2AppM (m := Feijoa.Cost) e).val =
        Feijoa.Frontend.V2.collectV2App e :=
  @Feijoa.Frontend.V2.collectV2AppM_val

example :
    ∀ (e : Feijoa.Frontend.SExpr),
      (Feijoa.Frontend.V2.collectSAppM (m := Feijoa.Cost) e).cost =
        Feijoa.Frontend.V2.sExprAppDepth e + 1 :=
  @Feijoa.Frontend.V2.collectSAppM_cost

example :
    ∀ (e : Feijoa.Frontend.SExpr),
      (Feijoa.Frontend.V2.collectSAppM (m := Feijoa.Cost) e).val =
        Feijoa.Frontend.V2.collectSApp e :=
  @Feijoa.Frontend.V2.collectSAppM_val

example :
    ∀ (isLocal : Bool) (arity : Nat)
      (v2Lvls? : Option (List Feijoa.Frontend.SLvl)) (v1Lvls : List Feijoa.Frontend.SLvl),
      (Feijoa.Frontend.V2.lvlsMatchM (m := Feijoa.Cost) isLocal arity v2Lvls? v1Lvls).cost ≤
        Feijoa.Frontend.V2.lvlsMatchBound v2Lvls? v1Lvls :=
  @Feijoa.Frontend.V2.lvlsMatchM_cost

example :
    ∀ (isLocal : Bool) (arity : Nat)
      (v2Lvls? : Option (List Feijoa.Frontend.SLvl)) (v1Lvls : List Feijoa.Frontend.SLvl),
      (Feijoa.Frontend.V2.lvlsMatchM (m := Feijoa.Cost) isLocal arity v2Lvls? v1Lvls).val =
        Feijoa.Frontend.V2.lvlsMatch isLocal arity v2Lvls? v1Lvls :=
  @Feijoa.Frontend.V2.lvlsMatchM_val

example :
    ∀ (selfLvlParams : List Feijoa.Frontend.Name)
      (v2Lvls? : Option (List Feijoa.Frontend.SLvl)),
      (Feijoa.Frontend.V2.recLvlsMatchM (m := Feijoa.Cost) selfLvlParams v2Lvls?).cost ≤
        Feijoa.Frontend.V2.recLvlsMatchBound selfLvlParams :=
  @Feijoa.Frontend.V2.recLvlsMatchM_cost

example :
    ∀ (selfLvlParams : List Feijoa.Frontend.Name)
      (v2Lvls? : Option (List Feijoa.Frontend.SLvl)),
      (Feijoa.Frontend.V2.recLvlsMatchM (m := Feijoa.Cost) selfLvlParams v2Lvls?).val =
        Feijoa.Frontend.V2.recLvlsMatch selfLvlParams v2Lvls? :=
  @Feijoa.Frontend.V2.recLvlsMatchM_val

example :
    ∀ (scrutName recVar : Feijoa.Frontend.Name)
      (ps : List Feijoa.Frontend.Name) (as : List Feijoa.Frontend.V2.V2Expr),
      (Feijoa.Frontend.V2.matchRecArgsM (m := Feijoa.Cost) scrutName recVar ps as).cost ≤
        Feijoa.Frontend.V2.matchRecArgsBound scrutName recVar ps :=
  @Feijoa.Frontend.V2.matchRecArgsM_cost

example :
    ∀ (scrutName recVar : Feijoa.Frontend.Name)
      (ps : List Feijoa.Frontend.Name) (as : List Feijoa.Frontend.V2.V2Expr),
      (Feijoa.Frontend.V2.matchRecArgsM (m := Feijoa.Cost) scrutName recVar ps as).val =
        Feijoa.Frontend.V2.matchRecArgs scrutName recVar ps as :=
  @Feijoa.Frontend.V2.matchRecArgsM_val

example :
    ∀ (chkM : Feijoa.Frontend.V2.ValCtx → Feijoa.Frontend.V2.V2Expr → Feijoa.Frontend.SExpr → Feijoa.Cost Bool)
      (ctx : Feijoa.Frontend.V2.ValCtx) (ms : List Feijoa.Frontend.V2.BinderMode)
      (v2s : List Feijoa.Frontend.V2.V2Expr) (v1s : List Feijoa.Frontend.SExpr),
      (Feijoa.Frontend.V2.checkV2ArgsM (m := Feijoa.Cost) chkM ctx ms v2s v1s).cost ≤
        v1s.length + 1 + Feijoa.Frontend.V2.v2ArgsCallCost chkM ctx ms v2s v1s :=
  @Feijoa.Frontend.V2.checkV2ArgsM_cost

example :
    ∀ (chkM : Feijoa.Frontend.V2.ValCtx → Feijoa.Frontend.V2.V2Expr → Feijoa.Frontend.SExpr → Feijoa.Cost Bool)
      (chk : Feijoa.Frontend.V2.ValCtx → Feijoa.Frontend.V2.V2Expr → Feijoa.Frontend.SExpr → Bool)
      (_ : ∀ c a b, (chkM c a b).val = chk c a b)
      (ctx : Feijoa.Frontend.V2.ValCtx) (ms : List Feijoa.Frontend.V2.BinderMode)
      (v2s : List Feijoa.Frontend.V2.V2Expr) (v1s : List Feijoa.Frontend.SExpr),
      (Feijoa.Frontend.V2.checkV2ArgsM (m := Feijoa.Cost) chkM ctx ms v2s v1s).val =
        Feijoa.Frontend.V2.checkV2Args chk ctx ms v2s v1s :=
  @Feijoa.Frontend.V2.checkV2ArgsM_val

example :
    ∀ (goM : Feijoa.Frontend.V2.ValCtx → Feijoa.Frontend.V2.V2Expr → Feijoa.Frontend.SExpr → Feijoa.Cost Bool)
      (ctx : Feijoa.Frontend.V2.ValCtx) (e : Feijoa.Frontend.V2.V2Expr) (v1 : Feijoa.Frontend.SExpr),
      (Feijoa.Frontend.V2.checkV2AppSpineM (m := Feijoa.Cost) goM ctx e v1).cost ≤
        Feijoa.Frontend.V2.appSpineOverhead ctx e v1 +
          Feijoa.Frontend.V2.globalSpineCallCost goM ctx e v1 +
          Feijoa.Frontend.V2.fallbackAppCallCost goM ctx e v1 :=
  @Feijoa.Frontend.V2.checkV2AppSpineM_cost

example :
    ∀ (goM : Feijoa.Frontend.V2.ValCtx → Feijoa.Frontend.V2.V2Expr → Feijoa.Frontend.SExpr → Feijoa.Cost Bool)
      (go : Feijoa.Frontend.V2.ValCtx → Feijoa.Frontend.V2.V2Expr → Feijoa.Frontend.SExpr → Bool)
      (_ : ∀ c a b, (goM c a b).val = go c a b)
      (ctx : Feijoa.Frontend.V2.ValCtx) (e : Feijoa.Frontend.V2.V2Expr) (v1 : Feijoa.Frontend.SExpr),
      (Feijoa.Frontend.V2.checkV2AppSpineM (m := Feijoa.Cost) goM ctx e v1).val =
        Feijoa.Frontend.V2.checkV2AppSpine go ctx e v1 :=
  @Feijoa.Frontend.V2.checkV2AppSpineM_val

-- Issue #100: `FastSubst` term substitution yields at most `sizeBound` times the node count.
example :
    ∀ {d m n : Nat} (s : Feijoa.Syntax.FastTSub d m n) (A : Feijoa.Syntax.Ty d n),
      (A.tsubstFast s).size ≤ A.size * s.sizeBound :=
  @Feijoa.Syntax.Ty.tsubstFast_size_le

example :
    ∀ {d m n : Nat} (s : Feijoa.Syntax.FastTSub d m n) (t : Feijoa.Syntax.Tm d n),
      (t.tsubstFast s).size ≤ t.size * s.sizeBound :=
  @Feijoa.Syntax.Tm.tsubstFast_size_le

-- Issue #100: a successful `zonk` leaves no solved term metavariable in its result.
example :
    ∀ (fuel : Nat) (st : Feijoa.Frontend.V2.ElabState) (t z : Feijoa.Frontend.V2.ETm),
      Feijoa.Frontend.V2.zonk fuel st t = .ok z →
      ∀ (id : Nat) (m : Feijoa.Frontend.V2.MetaEntry) (sol : Feijoa.Frontend.V2.ETm),
        Feijoa.Frontend.V2.lookupMeta st id = some m → m.sol = some sol → z.occursMeta id = false :=
  Feijoa.Frontend.V2.zonk_ok_zonked

-- Issue #100: `.letIn`'s tail keeps the β-redex or returns a term with no solved term metavariable.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.V2.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.V2.LocalEntry) (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (A' eVal' body' bodyTy : Feijoa.Frontend.V2.ETm)
      (expected? : Option Feijoa.Frontend.V2.ETm) (bZ vZ : Feijoa.Frontend.V2.ETm),
      Feijoa.Frontend.V2.zonk fuel st2 body' = .ok bZ → Feijoa.Frontend.V2.zonk fuel st2 eVal' = .ok vZ →
      (annotated = true → ∃ AZ, Feijoa.Frontend.V2.zonk fuel st2 A' = .ok AZ) →
      (∃ nm, (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal'
          body' bodyTy expected?).1 =
        .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
      ∀ (id : Nat) (m : Feijoa.Frontend.V2.MetaEntry) (sol : Feijoa.Frontend.V2.ETm),
        Feijoa.Frontend.V2.lookupMeta st2 id = some m → m.sol = some sol →
        (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body'
          bodyTy expected?).1.occursMeta id = false :=
  Feijoa.Frontend.V2.finishLetIn_body_zonked

-- Issue #100: with no expected type, `.letIn`'s returned type has no solved term metavariable.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.V2.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.V2.LocalEntry) (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (A' eVal' body' bodyTy : Feijoa.Frontend.V2.ETm)
      (tZ vZ : Feijoa.Frontend.V2.ETm),
      Feijoa.Frontend.V2.zonk fuel st2 bodyTy = .ok tZ → Feijoa.Frontend.V2.zonk fuel st2 eVal' = .ok vZ →
      ∀ (id : Nat) (m : Feijoa.Frontend.V2.MetaEntry) (sol : Feijoa.Frontend.V2.ETm),
        Feijoa.Frontend.V2.lookupMeta st2 id = some m → m.sol = some sol →
        (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body'
          bodyTy none).2.occursMeta id = false :=
  Feijoa.Frontend.V2.finishLetIn_retTy_zonked

-- Issue #100: `.letIn`'s tail keeps the β-redex or adds one value copy per use in the zonked body.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.V2.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.V2.LocalEntry) (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool) (A' eVal' body' bodyTy : Feijoa.Frontend.V2.ETm)
      (expected? : Option Feijoa.Frontend.V2.ETm) (bZ vZ AZ : Feijoa.Frontend.V2.ETm),
      Feijoa.Frontend.V2.zonk fuel st2 body' = .ok bZ → Feijoa.Frontend.V2.zonk fuel st2 eVal' = .ok vZ →
      (annotated = true → Feijoa.Frontend.V2.zonk fuel st2 A' = .ok AZ) →
      (∃ nm, (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal'
          body' bodyTy expected?).1 =
        .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
      (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body'
          bodyTy expected?).1.size ≤
        bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size) :=
  Feijoa.Frontend.V2.finishLetIn_size_le

-- Issue #98: single-pass `scanVarUsage` counts occurrences identically to `ETm.countVar`.
example :
    ∀ (whnfFuel : Nat) (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (st : Feijoa.Frontend.V2.ElabState) (lctx : List Feijoa.Frontend.V2.LocalEntry)
      (target : Nat) (t : Feijoa.Frontend.V2.ETm),
      (Feijoa.Frontend.V2.scanVarUsage whnfFuel globals st lctx target t).count =
        t.countVar target :=
  Feijoa.Frontend.V2.scanVarUsage_count_eq_countVar

-- Issue #98: on `zonk`-produced inputs (as passed by `elabV2Term`), `finishLetIn` leaves zero
-- solved term metavariables on BOTH the β-sharing branch and the zeta-expansion branch.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.V2.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.V2.LocalEntry) (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool)
      (A0 v0 b0 t0 A' eVal' body' bodyTy : Feijoa.Frontend.V2.ETm)
      (expected? : Option Feijoa.Frontend.V2.ETm),
      Feijoa.Frontend.V2.zonk fuel st2 A0 = .ok A' →
      Feijoa.Frontend.V2.zonk fuel st2 v0 = .ok eVal' →
      Feijoa.Frontend.V2.zonk fuel st2 b0 = .ok body' →
      Feijoa.Frontend.V2.zonk fuel st2 t0 = .ok bodyTy →
      ∀ (id : Nat) (m : Feijoa.Frontend.V2.MetaEntry) (sol : Feijoa.Frontend.V2.ETm),
        Feijoa.Frontend.V2.lookupMeta st2 id = some m → m.sol = some sol →
        (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal'
          body' bodyTy expected?).1.occursMeta id = false :=
  Feijoa.Frontend.V2.finishLetIn_zonked_all

-- Issue #98: multi-use non-dependent `let` bindings take the β-sharing branch with strictly linear
-- output size `body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4`.
example :
    ∀ (fuel : Nat) (st1 st2 : Feijoa.Frontend.V2.ElabState) (dctx : List Feijoa.Frontend.Name)
      (lctx : List Feijoa.Frontend.V2.LocalEntry) (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (decl x : Feijoa.Frontend.Name) (annotated : Bool)
      (A' eVal' body' bodyTy : Feijoa.Frontend.V2.ETm) (expected? : Option Feijoa.Frontend.V2.ETm)
      (AZ bZ tZ : Feijoa.Frontend.V2.ETm),
      Feijoa.Frontend.V2.zonk fuel st2 A' = .ok AZ →
      Feijoa.Frontend.V2.zonk fuel st2 body' = .ok bZ →
      Feijoa.Frontend.V2.zonk fuel st2 bodyTy = .ok tZ →
      2 ≤ bZ.countVar 0 →
      AZ.hasAnyMeta = false →
      tZ.hasAnyMeta = false →
      tZ.countVar 0 = 0 →
      (Feijoa.Frontend.V2.scanVarUsage fuel globals st2 ({ name := x, ty := AZ, val? := none } :: lctx)
        0 bZ).depUse = false →
      (match (Feijoa.Frontend.V2.scanVarUsage fuel globals st2
        ({ name := x, ty := AZ, val? := none } :: lctx) 0 bZ).ty? with
        | some tyS => tyS.countVar 0 == 0 | none => true) = true →
      (Feijoa.Frontend.V2.finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal'
        body' bodyTy expected?).1.size =
        body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4 :=
  Feijoa.Frontend.V2.finishLetIn_shares_size_eq

example :
    ∀ {k d m n : Nat} (σ : Feijoa.Syntax.DSub k d) (γ : Feijoa.Syntax.TSub d m n)
      (t : Feijoa.Syntax.Tm d n),
      (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (Feijoa.Syntax.TSub.dsubst σ γ) :=
  @Feijoa.Syntax.Tm.tsubst_dsubst_comm

example :
    ∀ {d p m n : Nat} (δ : Feijoa.Syntax.TSub d p m) (γ : Feijoa.Syntax.TSub d m n)
      (t : Feijoa.Syntax.Tm d n),
      (t.tsubst γ).tsubst δ = t.tsubst (Feijoa.Syntax.TSub.comp δ γ) :=
  @Feijoa.Syntax.Tm.tsubst_comp

example :
    ∀ (a b : Feijoa.Syntax.Lvl),
      Feijoa.Syntax.Lvl.leDec a b = true ↔ Feijoa.Syntax.Lvl.Le a b :=
  @Feijoa.Syntax.Lvl.leDec_iff

example :
    ∀ (a b : Feijoa.Syntax.Lvl),
      Feijoa.Syntax.Lvl.eqDec a b = true ↔ Feijoa.Syntax.Lvl.Eqv a b :=
  @Feijoa.Syntax.Lvl.eqDec_iff

example :
    ∀ (a b : Feijoa.Syntax.Lvl),
      Feijoa.Syntax.Lvl.ltDec a b = true ↔ Feijoa.Syntax.Lvl.Lt a b :=
  @Feijoa.Syntax.Lvl.ltDec_iff

example :
    ∀ {a b : Feijoa.Syntax.Lvl}, ¬ Feijoa.Syntax.Lvl.Eqv a b →
      ∃ ρ : Nat → Nat, a.eval ρ ≠ b.eval ρ :=
  @Feijoa.Syntax.Lvl.exists_ne_of_not_eqv

#print axioms Feijoa.Syntax.Ty.dsubst_id
#print axioms Feijoa.Syntax.Ty.dsubst_comp
#print axioms Feijoa.Syntax.Tm.tsubst_id
#print axioms Feijoa.Syntax.Tm.tsubst_dsubst_comm
#print axioms Feijoa.Syntax.Tm.tsubst_comp
#print axioms Feijoa.Syntax.Ty.shiftDT_size_eq
#print axioms Feijoa.Syntax.Tm.shiftDT_size_eq
#print axioms Feijoa.Syntax.Cof.dshiftAtM_cost
#print axioms Feijoa.Syntax.Cof.dshiftAtM_val
#print axioms Feijoa.Syntax.Ty.shiftDTM_cost
#print axioms Feijoa.Syntax.Tm.shiftDTM_cost
#print axioms Feijoa.Syntax.Ty.shiftDTM_val
#print axioms Feijoa.Syntax.Tm.shiftDTM_val
#print axioms Feijoa.Syntax.Cof.dsubstFastAtM_cost
#print axioms Feijoa.Syntax.Cof.dsubstFastAtM_val
#print axioms Feijoa.Syntax.Ty.dsubstFastAtM_cost
#print axioms Feijoa.Syntax.Tm.dsubstFastAtM_cost
#print axioms Feijoa.Syntax.Ty.dsubstFastAtM_val
#print axioms Feijoa.Syntax.Tm.dsubstFastAtM_val
#print axioms Feijoa.Syntax.shiftTermM_cost_le
#print axioms Feijoa.Syntax.shiftTermM_val
#print axioms Feijoa.Syntax.FastTSub.applyVarM_cost_le
#print axioms Feijoa.Syntax.FastTSub.applyVarM_val
#print axioms Feijoa.Syntax.Ty.tsubstFastAtM_cost_le
#print axioms Feijoa.Syntax.Tm.tsubstFastAtM_cost_le
#print axioms Feijoa.Syntax.Ty.tsubstFastAtM_val
#print axioms Feijoa.Syntax.Tm.tsubstFastAtM_val
#print axioms Feijoa.Syntax.Ty.tshiftFastM_cost
#print axioms Feijoa.Syntax.Ty.tshiftFastM_val
#print axioms Feijoa.Syntax.Ty.dshiftFastM_cost
#print axioms Feijoa.Syntax.Ty.dshiftFastM_val
#print axioms Feijoa.Syntax.Ty.dsubstFastM_cost
#print axioms Feijoa.Syntax.Ty.dsubstFastM_val
#print axioms Feijoa.Syntax.Ty.tsubstFastM_cost_le
#print axioms Feijoa.Syntax.Ty.tsubstFastM_val
#print axioms Feijoa.Syntax.Tm.tshiftFastM_cost
#print axioms Feijoa.Syntax.Tm.tshiftFastM_val
#print axioms Feijoa.Syntax.Tm.dshiftFastM_cost
#print axioms Feijoa.Syntax.Tm.dshiftFastM_val
#print axioms Feijoa.Syntax.Tm.dsubstFastM_cost
#print axioms Feijoa.Syntax.Tm.dsubstFastM_val
#print axioms Feijoa.Syntax.Tm.tsubstFastM_cost_le
#print axioms Feijoa.Syntax.Tm.tsubstFastM_val
#print axioms Feijoa.Extract.extCofSatIdBoolM_cost_le
#print axioms Feijoa.Extract.extCofSatIdBoolM_val
#print axioms Feijoa.Rules.listAppendM_cost
#print axioms Feijoa.Rules.listAppendM_val
#print axioms Feijoa.Rules.listAllM_cost_le
#print axioms Feijoa.Rules.listAllM_val
#print axioms Feijoa.Rules.listAnyM_cost_le
#print axioms Feijoa.Rules.listAnyM_val
#print axioms Feijoa.Rules.keep0M_cost_le
#print axioms Feijoa.Rules.keep0M_val
#print axioms Feijoa.Rules.down0M_cost
#print axioms Feijoa.Rules.down0M_val
#print axioms Feijoa.Rules.keepDown0M_cost_le
#print axioms Feijoa.Rules.keepDown0M_val
#print axioms Feijoa.Rules.prefixOntoM_cost
#print axioms Feijoa.Rules.prefixOntoM_val
#print axioms Feijoa.Rules.productM_cost
#print axioms Feijoa.Rules.productM_val
#print axioms Feijoa.Rules.cofNfM_cost_le
#print axioms Feijoa.Rules.cofNfM_val
#print axioms Feijoa.Rules.cofNfListM_cost
#print axioms Feijoa.Rules.cofNfListM_val
#print axioms Feijoa.Rules.mkUnifierIdLoopM_cost
#print axioms Feijoa.Rules.mkUnifierIdLoopM_val
#print axioms Feijoa.Rules.DimUnifier.idM_cost
#print axioms Feijoa.Rules.DimUnifier.idM_val
#print axioms Feijoa.Rules.assignUnifierLoopM_cost
#print axioms Feijoa.Rules.assignUnifierLoopM_val
#print axioms Feijoa.Rules.DimUnifier.assignM_cost
#print axioms Feijoa.Rules.DimUnifier.assignM_val
#print axioms Feijoa.Rules.cofSolveFastM_cost_le
#print axioms Feijoa.Rules.cofSolveFastM_val
#print axioms Feijoa.Rules.goalSatisfiedM_cost_le
#print axioms Feijoa.Rules.goalSatisfiedM_val
#print axioms Feijoa.Rules.consistentPrefixes_solvable
#print axioms Feijoa.Rules.entailsDfsM_cost_le
#print axioms Feijoa.Rules.entailsDfsM_val
#print axioms Feijoa.Rules.entailsFastM_cost_le
#print axioms Feijoa.Rules.entailsFastM_val
#print axioms Feijoa.Rules.entailsDecM_cost_le
#print axioms Feijoa.Rules.entailsDecM_val
#print axioms Feijoa.Rules.cofEqDecM_cost_le
#print axioms Feijoa.Rules.cofEqDecM_val
#print axioms Feijoa.Rules.choices_replicate_length
#print axioms Feijoa.Rules.consistentPrefixes_copies
#print axioms Feijoa.Rules.listFoldrM_cost_le
#print axioms Feijoa.Rules.listFoldrM_val
#print axioms Feijoa.Rules.consistentSubstsM_cost_le
#print axioms Feijoa.Rules.consistentSubstsM_val
#print axioms Feijoa.Rules.faceSubstsM_cost_le
#print axioms Feijoa.Rules.faceSubstsM_val
#print axioms Feijoa.Rules.consistentSubstsM_copies
#print axioms Feijoa.Syntax.Tm.closedShiftFastM_cost_le
#print axioms Feijoa.Syntax.Tm.closedShiftFastM_val
#print axioms Feijoa.Syntax.Sig.lookupM_cost
#print axioms Feijoa.Syntax.Sig.lookupM_val
#print axioms Feijoa.Syntax.peelAppsM_cost
#print axioms Feijoa.Syntax.peelAppsM_val
#print axioms Feijoa.Syntax.mkAppsM_cost
#print axioms Feijoa.Syntax.mkAppsM_val
#print axioms Feijoa.Syntax.betaSpineStepM_cost_le
#print axioms Feijoa.Syntax.betaSpineStepM_val
#print axioms Feijoa.Syntax.Tm.tsubst1FastM_cost_le
#print axioms Feijoa.Syntax.Tm.tsubst1FastM_val
#print axioms Feijoa.Syntax.Tm.tsubst2FastM_cost_le
#print axioms Feijoa.Syntax.Tm.tsubst2FastM_val
#print axioms Feijoa.Syntax.Tm.tsubst3FastM_cost_le
#print axioms Feijoa.Syntax.Tm.tsubst3FastM_val
#print axioms Feijoa.Syntax.Tm.dsubst1FastM_cost
#print axioms Feijoa.Syntax.Tm.dsubst1FastM_val
#print axioms Feijoa.Kernel.whnfTyFast_eq
#print axioms Feijoa.Kernel.whnfTmFast_eq
#print axioms Feijoa.Kernel.whnfTyFast_sound
#print axioms Feijoa.Kernel.whnfTmFast_sound
#print axioms Feijoa.Kernel.whnfTyFast_mono
#print axioms Feijoa.Kernel.whnfTmFast_mono
#print axioms Feijoa.Syntax.FaceCtx.dshiftFastM_cost
#print axioms Feijoa.Syntax.FaceCtx.dshiftFastM_val
#print axioms Feijoa.Syntax.Ctx.dshiftFastM_cost
#print axioms Feijoa.Syntax.Ctx.dshiftFastM_val
#print axioms Feijoa.Syntax.Ctx.lookupFastM_cost_le
#print axioms Feijoa.Syntax.Ctx.lookupFastM_val
#print axioms Feijoa.Syntax.Ty.closedShiftFastM_cost_le
#print axioms Feijoa.Syntax.Ty.closedShiftFastM_val
#print axioms Feijoa.Syntax.Ty.tsubst1FastM_cost_le
#print axioms Feijoa.Syntax.Ty.tsubst1FastM_val
#print axioms Feijoa.Syntax.Ty.tsubst2FastM_cost_le
#print axioms Feijoa.Syntax.Ty.tsubst2FastM_val
#print axioms Feijoa.Syntax.Ty.dsubst1FastM_cost
#print axioms Feijoa.Syntax.Ty.dsubst1FastM_val
#print axioms Feijoa.Syntax.comPathPReductFastM_cost
#print axioms Feijoa.Syntax.comPathPReductFastM_val
#print axioms Feijoa.Kernel.lvlListLenEqM_cost
#print axioms Feijoa.Kernel.lvlListLenEqM_val
#print axioms Feijoa.Kernel.tyDown0M_cost_le
#print axioms Feijoa.Kernel.tyDown0M_val
#print axioms Feijoa.Kernel.decodeIfF3TyM_cost_le
#print axioms Feijoa.Kernel.decodeIfF3TyM_val
#print axioms Feijoa.Kernel.synthNeutralTyWithM_val
#print axioms Feijoa.Kernel.convTy_eq
#print axioms Feijoa.Kernel.convTm_eq
#print axioms Feijoa.Kernel.convNeut_eq
#print axioms Feijoa.Syntax.Lvl.varsSuccM_cost
#print axioms Feijoa.Syntax.Lvl.varsSuccM_val
#print axioms Feijoa.Syntax.Lvl.floorVarsM_cost
#print axioms Feijoa.Syntax.Lvl.floorVarsM_val
#print axioms Feijoa.Syntax.Lvl.nfM_val
#print axioms Feijoa.Syntax.Lvl.nfM_cost_le
#print axioms Feijoa.Syntax.Lvl.leDecM_val
#print axioms Feijoa.Syntax.Lvl.leDecM_cost_le
#print axioms Feijoa.Syntax.Lvl.eqDecM_val
#print axioms Feijoa.Syntax.Lvl.eqDecM_cost_le
#print axioms Feijoa.Syntax.Lvl.listEqDecM_val
#print axioms Feijoa.Syntax.Lvl.listEqDecM_cost_le
#print axioms Feijoa.Syntax.Ctx.dsubstFastM_cost
#print axioms Feijoa.Syntax.Ctx.dsubstFastM_val
#print axioms Feijoa.Syntax.Ty.listMotiveFastM_cost
#print axioms Feijoa.Syntax.Ty.listMotiveFastM_val
#print axioms Feijoa.Syntax.Tm.reflIdFastM_cost
#print axioms Feijoa.Syntax.Tm.reflIdFastM_val
#print axioms Feijoa.Syntax.truncSqTyFastM_val
#print axioms Feijoa.Syntax.quotEqTyFastM_val
#print axioms Feijoa.Syntax.quotSetTyFastM_val
#print axioms Feijoa.Syntax.truncSqTyFastM_cost_le
#print axioms Feijoa.Syntax.quotEqTyFastM_cost_le
#print axioms Feijoa.Syntax.quotSetTyFastM_cost_le
#print axioms Feijoa.Kernel.hasLitArgM_val
#print axioms Feijoa.Kernel.hasLitArgM_cost_le
#print axioms Feijoa.Kernel.peelSuccM_val
#print axioms Feijoa.Kernel.peelSuccM_cost_le
#print axioms Feijoa.Kernel.litRecM_val
#print axioms Feijoa.Kernel.applyBetaSpineM_val
#print axioms Feijoa.Kernel.stripLazyHeadM_val
#print axioms Feijoa.Kernel.unfoldConstHeadOnceM_val
#print axioms Feijoa.Kernel.sameFastHeadM_val
#print axioms Feijoa.Kernel.convBranchesM_val
#print axioms Feijoa.Kernel.convTmWithM_refl_cost
#print axioms Feijoa.Kernel.convTyWithM_refl_cost
#print axioms Feijoa.Kernel.convTmWithM_d18_0
#print axioms Feijoa.Kernel.convTmWithM_d18_3
#print axioms Feijoa.Kernel.convTmWithM_d18_6
#print axioms Feijoa.Kernel.convTmWithM_d18_12
#print axioms Feijoa.Kernel.dshift_tyDown0
#print axioms Feijoa.Syntax.Tm.lsubstFast_eq
#print axioms Feijoa.Syntax.Ty.lsubstM_cost_le
#print axioms Feijoa.Syntax.Tm.lsubstM_cost_le
#print axioms Feijoa.Syntax.Ty.lsubstM_val
#print axioms Feijoa.Syntax.Tm.lsubstM_val
#print axioms Feijoa.Syntax.Cof.beqFast_eq
#print axioms Feijoa.Syntax.Ty.beqFast_eq
#print axioms Feijoa.Syntax.Tm.beqFast_eq
#print axioms Feijoa.Syntax.Cof.beqM_cost_le
#print axioms Feijoa.Syntax.Ty.beqM_cost_le
#print axioms Feijoa.Syntax.Tm.beqM_cost_le
#print axioms Feijoa.Syntax.Cof.beqM_val
#print axioms Feijoa.Syntax.Ty.beqM_val
#print axioms Feijoa.Syntax.Tm.beqM_val
#print axioms Feijoa.Extract.extWhnfTmFast_eq
#print axioms Feijoa.Extract.extNormTyFast_eq
#print axioms Feijoa.Extract.extWhnfTyM_val
#print axioms Feijoa.Extract.extWhnfTmM_val
#print axioms Feijoa.Extract.extNormTyM_val
#print axioms Feijoa.Syntax.Lvl.listLenEqM_val
#print axioms Feijoa.Syntax.Lvl.listLenEqM_cost
#print axioms Feijoa.Syntax.Ty.isF2SkeletonM_val
#print axioms Feijoa.Syntax.Ty.isF2SkeletonM_cost_le
#print axioms Feijoa.Syntax.fhcomFillFastM_cost
#print axioms Feijoa.Syntax.fhcomFillFastM_val
#print axioms Feijoa.Syntax.fhcomFillFast_weight
#print axioms Feijoa.Syntax.coeQuotEqRLineFastM_val
#print axioms Feijoa.Syntax.coeQuotEqRLineFastM_cost_le
#print axioms Feijoa.Syntax.comPiReductFastM_val
#print axioms Feijoa.Syntax.comPiReductFastM_cost_le
#print axioms Feijoa.Syntax.comSigmaReductFastM_val
#print axioms Feijoa.Syntax.comSigmaReductFastM_cost_le
#print axioms Feijoa.Syntax.s1RecFhcomReductFastM_val
#print axioms Feijoa.Syntax.s1RecFhcomReductFastM_cost_le
#print axioms Feijoa.Syntax.suspRecFhcomReductFastM_val
#print axioms Feijoa.Syntax.suspRecFhcomReductFastM_cost_le
#print axioms Feijoa.Syntax.comSuspReductFastM_val
#print axioms Feijoa.Syntax.comSuspReductFastM_cost
#print axioms Feijoa.Syntax.coeSuspFhcomReductFastM_val
#print axioms Feijoa.Syntax.coeSuspFhcomReductFastM_cost
#print axioms Feijoa.Syntax.truncRecFhcomReductFastM_val
#print axioms Feijoa.Syntax.truncRecFhcomReductFastM_cost_le
#print axioms Feijoa.Syntax.comTruncReductFastM_val
#print axioms Feijoa.Syntax.comTruncReductFastM_cost
#print axioms Feijoa.Syntax.coeTruncFhcomReductFastM_val
#print axioms Feijoa.Syntax.coeTruncFhcomReductFastM_cost
#print axioms Feijoa.Syntax.comIdReductFastM_val
#print axioms Feijoa.Syntax.comIdReductFastM_cost
#print axioms Feijoa.Syntax.coeIdIdInReductFastM_val
#print axioms Feijoa.Syntax.coeIdIdInReductFastM_cost
#print axioms Feijoa.Syntax.coeIdFhcomReductFastM_val
#print axioms Feijoa.Syntax.coeIdFhcomReductFastM_cost
#print axioms Feijoa.Syntax.idRecIdInReductFastM_val
#print axioms Feijoa.Syntax.idRecIdInReductFastM_cost_le
#print axioms Feijoa.Syntax.idRecFhcomReductFastM_val
#print axioms Feijoa.Syntax.idRecFhcomReductFastM_cost_le
#print axioms Feijoa.Syntax.quotRecTruncReductFastM_val
#print axioms Feijoa.Syntax.quotRecTruncReductFastM_cost
#print axioms Feijoa.Syntax.quotRecFhcomReductFastM_val
#print axioms Feijoa.Syntax.quotRecFhcomReductFastM_cost_le
#print axioms Feijoa.Syntax.coeQuotEqReductFastM_val
#print axioms Feijoa.Syntax.coeQuotEqReductFastM_cost_le
#print axioms Feijoa.Syntax.coeQuotTruncReductFastM_val
#print axioms Feijoa.Syntax.coeQuotTruncReductFastM_cost
#print axioms Feijoa.Syntax.comQuotReductFastM_val
#print axioms Feijoa.Syntax.comQuotReductFastM_cost
#print axioms Feijoa.Syntax.coeQuotFhcomReductFastM_val
#print axioms Feijoa.Syntax.coeQuotFhcomReductFastM_cost
#print axioms Feijoa.Syntax.pushoutRecFhcomReductFastM_val
#print axioms Feijoa.Syntax.pushoutRecFhcomReductFastM_cost_le
#print axioms Feijoa.Syntax.coePushoutGlueReductFastM_val
#print axioms Feijoa.Syntax.coePushoutGlueReductFastM_cost
#print axioms Feijoa.Syntax.comPushoutReductFastM_val
#print axioms Feijoa.Syntax.comPushoutReductFastM_cost
#print axioms Feijoa.Syntax.coePushoutFhcomReductFastM_val
#print axioms Feijoa.Syntax.coePushoutFhcomReductFastM_cost
#print axioms Feijoa.Syntax.Tm.hcomFastM_val
#print axioms Feijoa.Syntax.Tm.hcomFastM_cost
#print axioms Feijoa.Syntax.hfiberFastM_val
#print axioms Feijoa.Syntax.hfiberFastM_cost
#print axioms Feijoa.Syntax.hfiberFast_weight
#print axioms Feijoa.Syntax.isContrFastM_val
#print axioms Feijoa.Syntax.isContrFastM_cost
#print axioms Feijoa.Syntax.glueToFiberFastM_val
#print axioms Feijoa.Syntax.glueToFiberFastM_cost
#print axioms Feijoa.Syntax.glueToFiberFast_weight
#print axioms Feijoa.Syntax.contrExtendFastM_val
#print axioms Feijoa.Syntax.contrExtendFastM_cost
#print axioms Feijoa.Syntax.contrExtendFast_weight
#print axioms Feijoa.Syntax.wglueFastM_val
#print axioms Feijoa.Syntax.wglueFastM_cost
#print axioms Feijoa.Syntax.isEquivTyFastM_val
#print axioms Feijoa.Syntax.isEquivTyFastM_cost
#print axioms Feijoa.Syntax.idEquivFastM_val
#print axioms Feijoa.Syntax.idEquivFastM_cost
#print axioms Feijoa.Syntax.icomGlueFastM_val
#print axioms Feijoa.Syntax.icomGlueFastM_cost
#print axioms Feijoa.Syntax.equivTyFastM_val
#print axioms Feijoa.Syntax.equivTyFastM_cost
#print axioms Feijoa.Syntax.comGlueReductFastM_val
#print axioms Feijoa.Syntax.comGlueReductFastM_cost
#print axioms Feijoa.Syntax.comUReductFastM_val
#print axioms Feijoa.Syntax.comUReductFastM_cost
#print axioms Feijoa.Syntax.Cof.dshiftFastM_cost
#print axioms Feijoa.Syntax.Cof.dshiftFastM_val
#print axioms Feijoa.Syntax.Cof.dsubst1FastM_cost
#print axioms Feijoa.Syntax.Cof.dsubst1FastM_val
#print axioms Feijoa.Frontend.nameEqM_cost
#print axioms Feijoa.Frontend.nameEqM_val
#print axioms Feijoa.Frontend.modNameEqM_cost
#print axioms Feijoa.Frontend.modNameEqM_val
#print axioms Feijoa.Frontend.V2.collectV2AppM_cost
#print axioms Feijoa.Frontend.V2.collectV2AppM_val
#print axioms Feijoa.Frontend.V2.collectSAppM_cost
#print axioms Feijoa.Frontend.V2.collectSAppM_val
#print axioms Feijoa.Frontend.V2.lvlsMatchM_cost
#print axioms Feijoa.Frontend.V2.lvlsMatchM_val
#print axioms Feijoa.Frontend.V2.recLvlsMatchM_cost
#print axioms Feijoa.Frontend.V2.recLvlsMatchM_val
#print axioms Feijoa.Frontend.V2.matchRecArgsM_cost
#print axioms Feijoa.Frontend.V2.matchRecArgsM_val
#print axioms Feijoa.Frontend.V2.checkV2ArgsM_cost
#print axioms Feijoa.Frontend.V2.checkV2ArgsM_val
#print axioms Feijoa.Frontend.V2.checkV2AppSpineM_cost
#print axioms Feijoa.Frontend.V2.checkV2AppSpineM_val
#print axioms Feijoa.Syntax.Ty.tsubstFast_size_le
#print axioms Feijoa.Syntax.Tm.tsubstFast_size_le
#print axioms Feijoa.Frontend.V2.zonk_ok_zonked
#print axioms Feijoa.Frontend.V2.finishLetIn_body_zonked
#print axioms Feijoa.Frontend.V2.finishLetIn_retTy_zonked
#print axioms Feijoa.Frontend.V2.finishLetIn_size_le
#print axioms Feijoa.Frontend.V2.scanVarUsage_count_eq_countVar
#print axioms Feijoa.Frontend.V2.finishLetIn_zonked_all
#print axioms Feijoa.Frontend.V2.finishLetIn_shares_size_eq
#print axioms Feijoa.Syntax.Lvl.leDec_iff
#print axioms Feijoa.Syntax.Lvl.eqDec_iff
#print axioms Feijoa.Syntax.Lvl.ltDec_iff
#print axioms Feijoa.Syntax.Lvl.exists_ne_of_not_eqv

/-! ### Issue #125: the HIT & cubical reducts off `Fin.cases`

The kernel (`Whnf`, `Conv`) and the extraction reducer build every `com`/`coe`/`quot`/HIT reduct
and eliminator premise type through `Feijoa.Syntax.FastSubst.Reducts`. Each zero-closure twin equals
the declarative reduct of `Feijoa.Syntax.Subst`, which stays the specification. -/

section
open Feijoa.Syntax

example :
    ∀ {d : Nat} (r : Dim d), r.dshiftFast = r.dshift :=
  @Feijoa.Syntax.Dim.dshiftFast_eq

example :
    ∀ {d : Nat} (a : Cof d), a.dshiftFast = a.dshift :=
  @Feijoa.Syntax.Cof.dshiftFast_eq

example :
    ∀ {d : Nat} (a : Cof (d + 1)) (r : Dim d), a.dsubst1Fast r = Cof.dsubst1 r a :=
  @Feijoa.Syntax.Cof.dsubst1Fast_eq

example :
    ∀ {d : Nat} (Φ : FaceCtx d), Φ.dshiftFast = Φ.dshift :=
  @Feijoa.Syntax.FaceCtx.dshiftFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n), A.dwk1Fast = A.dsubst DSub.wk1 :=
  @Feijoa.Syntax.Ty.dwk1Fast_eq

example :
    ∀ {d n : Nat} (t : Tm (d + 1) n), t.dwk1Fast = t.dsubst DSub.wk1 :=
  @Feijoa.Syntax.Tm.dwk1Fast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 2) n), A.dswap01Fast = A.dsubst DSub.swap01 :=
  @Feijoa.Syntax.Ty.dswap01Fast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      Tm.hcomFast A r r' φ t b = Tm.hcom A r r' φ t b :=
  @Feijoa.Syntax.Tm.hcomFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comPiReductFast A B r r' φ t b = comPiReduct A B r r' φ t b :=
  @Feijoa.Syntax.comPiReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comSigmaReductFast A B r r' φ t b = comSigmaReduct A B r r' φ t b :=
  @Feijoa.Syntax.comSigmaReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comPathPReductFast A a0 a1 r r' φ t b = comPathPReduct A a0 a1 r r' φ t b :=
  @Feijoa.Syntax.comPathPReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      fhcomFillFast A r φ t b = fhcomFill A r φ t b :=
  @Feijoa.Syntax.fhcomFillFast_eq

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      s1RecFhcomReductFast C b l r r' φ t a = s1RecFhcomReduct C b l r r' φ t a :=
  @Feijoa.Syntax.s1RecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      suspRecFhcomReductFast A C nTerm sTerm m r r' φ t a = suspRecFhcomReduct A C nTerm sTerm m r r' φ t a :=
  @Feijoa.Syntax.suspRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comSuspReductFast A r r' φ u b = comSuspReduct A r r' φ u b :=
  @Feijoa.Syntax.comSuspReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeSuspFhcomReductFast A r r' s s' ψ v c = coeSuspFhcomReduct A r r' s s' ψ v c :=
  @Feijoa.Syntax.coeSuspFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)),
      truncSqTyFast A C = truncSqTy A C :=
  @Feijoa.Syntax.truncSqTyFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      truncRecFhcomReductFast A C f sq r r' φ t a = truncRecFhcomReduct A C f sq r r' φ t a :=
  @Feijoa.Syntax.truncRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comTruncReductFast A r r' φ u b = comTruncReduct A r r' φ u b :=
  @Feijoa.Syntax.comTruncReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeTruncFhcomReductFast A r r' s s' ψ v c = coeTruncFhcomReduct A r r' s s' ψ v c :=
  @Feijoa.Syntax.coeTruncFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comIdReductFast A a0 a1 r r' φ u b = comIdReduct A a0 a1 r r' φ u b :=
  @Feijoa.Syntax.comIdReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n),
      coeIdIdInReductFast A a0 a1 r r' φ p = coeIdIdInReduct A a0 a1 r r' φ p :=
  @Feijoa.Syntax.coeIdIdInReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c = coeIdFhcomReduct A a0 a1 r r' s s' ψ v c :=
  @Feijoa.Syntax.coeIdFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n),
      idRecIdInReductFast A a0 C dTerm φ p = idRecIdInReduct A a0 C dTerm φ p :=
  @Feijoa.Syntax.idRecIdInReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      idRecFhcomReductFast A a0 a1 C dTerm r r' φ t a = idRecFhcomReduct A a0 a1 C dTerm r r' φ t a :=
  @Feijoa.Syntax.idRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (a : Tm d n),
      Tm.reflIdFast a = Tm.reflId a :=
  @Feijoa.Syntax.Tm.reflIdFast_eq

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn b : Tm d n),
      hfiberFast A B fn b = hfiber A B fn b :=
  @Feijoa.Syntax.hfiberFast_eq

example :
    ∀ {d n : Nat} (C : Ty d n),
      isContrFast C = isContr C :=
  @Feijoa.Syntax.isContrFast_eq

example :
    ∀ {d n : Nat} (A B : Ty d n) (fn : Tm d n),
      isEquivTyFast A B fn = isEquivTy A B fn :=
  @Feijoa.Syntax.isEquivTyFast_eq

example :
    ∀ {d n : Nat} (A B : Ty d n),
      equivTyFast A B = equivTy A B :=
  @Feijoa.Syntax.equivTyFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n),
      idEquivFast A = idEquiv A :=
  @Feijoa.Syntax.idEquivFast_eq

example :
    ∀ {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n),
      glueToFiberFast α f B g = glueToFiber α f B g :=
  @Feijoa.Syntax.glueToFiberFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n),
      contrExtendFast A contr β x = contrExtend A contr β x :=
  @Feijoa.Syntax.contrExtendFast_eq

example :
    ∀ {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n) (h b : Tm d n) (β : Cof d) (g : Tm d n),
      wglueFast α T f B h b β g = wglue α T f B h b β g :=
  @Feijoa.Syntax.wglueFast_eq

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      icomGlueFast α T f B r r' c t b = icomGlue α T f B r r' c t b :=
  @Feijoa.Syntax.icomGlueFast_eq

example :
    ∀ {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comGlueReductFast α T f B r r' c t b = comGlueReduct α T f B r r' c t b :=
  @Feijoa.Syntax.comGlueReductFast_eq

example :
    ∀ {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n),
      comUReductFast r r' α t b = comUReduct r r' α t b :=
  @Feijoa.Syntax.comUReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)),
      quotEqTyFast A R C f = quotEqTy A R C f :=
  @Feijoa.Syntax.quotEqTyFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)),
      quotSetTyFast A R C = quotSetTy A R C :=
  @Feijoa.Syntax.quotSetTyFast_eq

example :
    ∀ {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d),
      quotRecTruncReductFast C f eq tr x y p q r s = quotRecTruncReduct C f eq tr x y p q r s :=
  @Feijoa.Syntax.quotRecTruncReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      quotRecFhcomReductFast A R C f eq tr r r' φ t a = quotRecFhcomReduct A R C f eq tr r r' φ t a :=
  @Feijoa.Syntax.quotRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n),
      coeQuotEqRLineFast A R r a0 a1 = coeQuotEqRLine A R r a0 a1 :=
  @Feijoa.Syntax.coeQuotEqRLineFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d),
      coeQuotEqReductFast A R r r' a0 a1 rel s = coeQuotEqReduct A R r r' a0 a1 rel s :=
  @Feijoa.Syntax.coeQuotEqReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d),
      coeQuotTruncReductFast A R t0 t1 x y p q r s = coeQuotTruncReduct A R t0 t1 x y p q r s :=
  @Feijoa.Syntax.coeQuotTruncReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comQuotReductFast A R r r' φ u b = comQuotReduct A R r r' φ u b :=
  @Feijoa.Syntax.comQuotReductFast_eq

example :
    ∀ {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coeQuotFhcomReductFast A R r r' s s' ψ v c = coeQuotFhcomReduct A R r r' s s' ψ v c :=
  @Feijoa.Syntax.coeQuotFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n),
      pushoutRecFhcomReductFast A B C f g M fl fr fg r r' φ t a = pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a :=
  @Feijoa.Syntax.pushoutRecFhcomReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d),
      coePushoutGlueReductFast A B C f g r r' c s = coePushoutGlueReduct A B C f g r r' c s :=
  @Feijoa.Syntax.coePushoutGlueReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n),
      comPushoutReductFast A B C f g r r' φ u b = comPushoutReduct A B C f g r r' φ u b :=
  @Feijoa.Syntax.comPushoutReductFast_eq

example :
    ∀ {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n),
      coePushoutFhcomReductFast A B C f g r r' s s' ψ v c = coePushoutFhcomReduct A B C f g r r' s s' ψ v c :=
  @Feijoa.Syntax.coePushoutFhcomReductFast_eq

example :
    ∀ (φ : Cof 0), Feijoa.Extract.extCofEval0 φ = Feijoa.Extract.extCofSatBool DSub.id φ :=
  @Feijoa.Extract.extCofEval0_eq

example :
    ∀ {d : Nat} (a : Cof d), Feijoa.Extract.extCofSatIdBool a = Feijoa.Extract.extCofSatBool DSub.id a :=
  @Feijoa.Extract.extCofSatIdBool_eq

example :
    ∀ {d : Nat} (k : Nat) (r : Feijoa.Syntax.Dim (d + k)),
      Feijoa.Kernel.dimDownAt k (r.subst (Feijoa.Kernel.shiftAt k)) = some r :=
  @Feijoa.Kernel.dimDownAt_shiftAt

example :
    ∀ {d : Nat} (k : Nat) (r : Feijoa.Syntax.Dim (d + k + 1)) (r' : Feijoa.Syntax.Dim (d + k)),
      Feijoa.Kernel.dimDownAt k r = some r' ↔ r'.subst (Feijoa.Kernel.shiftAt k) = r :=
  @Feijoa.Kernel.dimDownAt_eq_some_iff

end

#print axioms Feijoa.Syntax.Dim.dshiftFast_eq
#print axioms Feijoa.Syntax.Cof.dshiftFast_eq
#print axioms Feijoa.Syntax.Cof.dsubst1Fast_eq
#print axioms Feijoa.Syntax.FaceCtx.dshiftFast_eq
#print axioms Feijoa.Syntax.Ty.dwk1Fast_eq
#print axioms Feijoa.Syntax.Tm.dwk1Fast_eq
#print axioms Feijoa.Syntax.Ty.dswap01Fast_eq
#print axioms Feijoa.Syntax.Tm.hcomFast_eq
#print axioms Feijoa.Syntax.comPiReductFast_eq
#print axioms Feijoa.Syntax.comSigmaReductFast_eq
#print axioms Feijoa.Syntax.comPathPReductFast_eq
#print axioms Feijoa.Syntax.fhcomFillFast_eq
#print axioms Feijoa.Syntax.s1RecFhcomReductFast_eq
#print axioms Feijoa.Syntax.suspRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.comSuspReductFast_eq
#print axioms Feijoa.Syntax.coeSuspFhcomReductFast_eq
#print axioms Feijoa.Syntax.truncSqTyFast_eq
#print axioms Feijoa.Syntax.truncRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.comTruncReductFast_eq
#print axioms Feijoa.Syntax.coeTruncFhcomReductFast_eq
#print axioms Feijoa.Syntax.comIdReductFast_eq
#print axioms Feijoa.Syntax.coeIdIdInReductFast_eq
#print axioms Feijoa.Syntax.coeIdFhcomReductFast_eq
#print axioms Feijoa.Syntax.idRecIdInReductFast_eq
#print axioms Feijoa.Syntax.idRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.Tm.reflIdFast_eq
#print axioms Feijoa.Syntax.hfiberFast_eq
#print axioms Feijoa.Syntax.isContrFast_eq
#print axioms Feijoa.Syntax.isEquivTyFast_eq
#print axioms Feijoa.Syntax.equivTyFast_eq
#print axioms Feijoa.Syntax.idEquivFast_eq
#print axioms Feijoa.Syntax.glueToFiberFast_eq
#print axioms Feijoa.Syntax.contrExtendFast_eq
#print axioms Feijoa.Syntax.wglueFast_eq
#print axioms Feijoa.Syntax.icomGlueFast_eq
#print axioms Feijoa.Syntax.comGlueReductFast_eq
#print axioms Feijoa.Syntax.comUReductFast_eq
#print axioms Feijoa.Syntax.quotEqTyFast_eq
#print axioms Feijoa.Syntax.quotSetTyFast_eq
#print axioms Feijoa.Syntax.quotRecTruncReductFast_eq
#print axioms Feijoa.Syntax.quotRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.coeQuotEqRLineFast_eq
#print axioms Feijoa.Syntax.coeQuotEqReductFast_eq
#print axioms Feijoa.Syntax.coeQuotTruncReductFast_eq
#print axioms Feijoa.Syntax.comQuotReductFast_eq
#print axioms Feijoa.Syntax.coeQuotFhcomReductFast_eq
#print axioms Feijoa.Syntax.pushoutRecFhcomReductFast_eq
#print axioms Feijoa.Syntax.coePushoutGlueReductFast_eq
#print axioms Feijoa.Syntax.comPushoutReductFast_eq
#print axioms Feijoa.Syntax.coePushoutFhcomReductFast_eq
#print axioms Feijoa.Kernel.dimDownAt_shiftAt
#print axioms Feijoa.Kernel.dimDownAt_eq_some_iff
#print axioms Feijoa.Extract.extCofEval0_eq
#print axioms Feijoa.Extract.extCofSatIdBool_eq

/-! ## Fragment `F1`/`F2` — Layer 2: Declarative Rules & Structural Stability -/

example :
    ∀ {S S' : Feijoa.Syntax.Sig} (_ : Feijoa.Rules.SigPrefix S S')
      {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
      {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A → Feijoa.Rules.HasType S' Φ Γ t A :=
  @Feijoa.Rules.HasType.sigWeaken

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A →
      ∀ {k : Nat} (σ : Feijoa.Syntax.DSub k d),
        Feijoa.Rules.HasType S (Φ.dsubst σ) (Γ.dsubst σ) (t.dsubst σ) (A.dsubst σ) :=
  @Feijoa.Rules.HasType.dsubst

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A →
      ∀ {m : Nat} {Δ : Feijoa.Syntax.Ctx d m} {ρ : Feijoa.Syntax.TRen m n},
        Feijoa.Rules.CtxWf S Φ Δ → Feijoa.Rules.RenValid Δ Γ ρ →
        Feijoa.Rules.HasType S Φ Δ (t.tren ρ) (A.tren ρ) :=
  @Feijoa.Rules.HasType.tren

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
      Feijoa.Rules.HasType S Φ Γ t A →
      ∀ {m : Nat} {Δ : Feijoa.Syntax.Ctx d m} {γ : Feijoa.Syntax.TSub d m n},
        Feijoa.Rules.CtxWf S Φ Δ → Feijoa.Rules.SubValid S Φ Δ Γ γ →
        Feijoa.Rules.HasType S Φ Δ (t.tsubst γ) (A.tsubst γ) :=
  @Feijoa.Rules.HasType.tsubst

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n}
      (ls : List Feijoa.Syntax.Lvl),
      Feijoa.Rules.HasType S Φ Γ t A →
      Feijoa.Rules.HasType S Φ (Γ.lsubst ls) (t.lsubst ls) (A.lsubst ls) :=
  @Feijoa.Rules.HasType.lsubst

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t A → Feijoa.Rules.TyWf S Φ Γ A :=
  @Feijoa.Rules.HasType.tyWf

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {A B : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyEq S Φ Γ A B →
        Feijoa.Rules.TyWf S Φ Γ A ∧ Feijoa.Rules.TyWf S Φ Γ B :=
  @Feijoa.Rules.TyEq.tyWfs

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t u : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TmEq S Φ Γ t u A →
        Feijoa.Rules.HasType S Φ Γ t A ∧ Feijoa.Rules.HasType S Φ Γ u A ∧ Feijoa.Rules.TyWf S Φ Γ A :=
  @Feijoa.Rules.TmEq.presup

#print axioms Feijoa.Rules.HasType.sigWeaken
#print axioms Feijoa.Rules.HasType.dsubst
#print axioms Feijoa.Rules.HasType.tren
#print axioms Feijoa.Rules.HasType.tsubst
#print axioms Feijoa.Rules.HasType.lsubst
#print axioms Feijoa.Rules.HasType.tyWf
#print axioms Feijoa.Rules.TyEq.tyWfs
#print axioms Feijoa.Rules.TmEq.presup

/-! ## Fragment `F1`/`F2`/`F3` — Layer 3: Verified Fuel-Bounded Kernel -/

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
        {Γ : Feijoa.Syntax.Ctx d n} {A A' : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyWf S Φ Γ A →
        Feijoa.Kernel.whnfTy fuel S Φ Γ A = .ok A' →
        Feijoa.Rules.TyEq S Φ Γ A A' ∧ Feijoa.Rules.TyWf S Φ Γ A' :=
  @Feijoa.Kernel.whnfTy_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
        {Γ : Feijoa.Syntax.Ctx d n} {t t' : Feijoa.Syntax.Tm d n} {T : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t T →
        Feijoa.Kernel.whnfTm fuel unfoldConst S Φ Γ t = .ok t' →
        Feijoa.Rules.TmEq S Φ Γ t t' T ∧ Feijoa.Rules.HasType S Φ Γ t' T :=
  @Feijoa.Kernel.whnfTm_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {A B : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.TyWf S Φ Γ A → Feijoa.Rules.TyWf S Φ Γ B →
        Feijoa.Kernel.convTy fuel S Φ Γ A B = .ok true →
        Feijoa.Rules.TyEq S Φ Γ A B :=
  @Feijoa.Kernel.convTy_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t u : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
        Feijoa.Rules.HasType S Φ Γ t A → Feijoa.Rules.HasType S Φ Γ u A →
        Feijoa.Kernel.convTm fuel S Φ Γ t u A = .ok true →
        Feijoa.Rules.TmEq S Φ Γ t u A :=
  @Feijoa.Kernel.convTm_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n},
        Feijoa.Rules.CtxWf S Φ Γ →
        ∀ (A : Feijoa.Syntax.Ty d n),
          Feijoa.Kernel.checkTyWf fuel S Φ Γ A = .ok () → Feijoa.Rules.TyWf S Φ Γ A :=
  @Feijoa.Kernel.checkTyWf_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n},
        Feijoa.Rules.CtxWf S Φ Γ →
        ∀ {t : Feijoa.Syntax.Tm d n} {T : Feijoa.Syntax.Ty d n},
          Feijoa.Kernel.inferType fuel S Φ Γ t = .ok T → Feijoa.Rules.HasType S Φ Γ t T :=
  @Feijoa.Kernel.inferType_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n},
        Feijoa.Rules.CtxWf S Φ Γ →
        ∀ {t : Feijoa.Syntax.Tm d n} {A : Feijoa.Syntax.Ty d n},
          Feijoa.Rules.TyWf S Φ Γ A →
          Feijoa.Kernel.checkType fuel S Φ Γ t A = .ok () → Feijoa.Rules.HasType S Φ Γ t A :=
  @Feijoa.Kernel.checkType_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ (fuel : Nat) (d : Feijoa.Syntax.Decl),
        Feijoa.Kernel.checkDecl fuel S d = .ok () →
        Feijoa.Rules.SigWf (S.snoc d) :=
  @Feijoa.Kernel.checkDecl_sound

example :
    ∀ (fuel : Nat) {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.checkSig fuel S = .ok () → Feijoa.Rules.SigWf S :=
  @Feijoa.Kernel.checkSig_sound

#print axioms Feijoa.Kernel.whnfTy_sound
#print axioms Feijoa.Kernel.whnfTm_sound
#print axioms Feijoa.Kernel.convTy_sound
#print axioms Feijoa.Kernel.convTm_sound
#print axioms Feijoa.Kernel.checkTyWf_sound
#print axioms Feijoa.Kernel.inferType_sound
#print axioms Feijoa.Kernel.checkType_sound
#print axioms Feijoa.Kernel.checkDecl_sound
#print axioms Feijoa.Kernel.checkSig_sound

/-! ## Layer `L5`: Fuel Monotonicity & Annotated Bidirectional Completeness -/

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (A : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.whnfTy f₁ S Φ Γ A)
          (Feijoa.Kernel.whnfTy f₂ S Φ Γ A) :=
  @Feijoa.Kernel.whnfTy_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (u : Bool) (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.whnfTm f₁ u S Φ Γ t)
          (Feijoa.Kernel.whnfTm f₂ u S Φ Γ t) :=
  @Feijoa.Kernel.whnfTm_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (A B : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.convTy f₁ S Φ Γ A B)
          (Feijoa.Kernel.convTy f₂ S Φ Γ A B) :=
  @Feijoa.Kernel.convTy_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n)
        (t u : Feijoa.Syntax.Tm d n) (A : Feijoa.Syntax.Ty d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.convTm f₁ S Φ Γ t u A)
          (Feijoa.Kernel.convTm f₂ S Φ Γ t u A) :=
  @Feijoa.Kernel.convTm_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.checkSig f₁ S)
          (Feijoa.Kernel.checkSig f₂ S) :=
  @Feijoa.Kernel.checkSig_mono

-- `M10.0n`: the literal evaluator used by conversion at `Nat` is sound and fuel-monotone.
example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d} {Γ : Feijoa.Syntax.Ctx d n}
        {t : Feijoa.Syntax.Tm d n} {r : Nat},
        Feijoa.Rules.HasType S Φ Γ t .nat →
        Feijoa.Kernel.evalNatLit fuel S Φ Γ t = .ok (some r) →
        Feijoa.Rules.TmEq S Φ Γ t (.natLit r) .nat :=
  @Feijoa.Kernel.evalNatLit_sound

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (S : Feijoa.Syntax.Sig) {d n : Nat}
        (Φ : Feijoa.Syntax.FaceCtx d) (Γ : Feijoa.Syntax.Ctx d n) (t : Feijoa.Syntax.Tm d n),
        Feijoa.Kernel.OutcomeLe
          (Feijoa.Kernel.evalNatLit f₁ S Φ Γ t)
          (Feijoa.Kernel.evalNatLit f₂ S Φ Γ t) :=
  @Feijoa.Kernel.evalNatLit_mono

example :
    ∀ {S : Feijoa.Syntax.Sig} {d : Feijoa.Syntax.Decl},
      Feijoa.Kernel.BidirDecl S d →
      ∃ fuel, Feijoa.Kernel.checkDecl fuel S d = .ok () :=
  @Feijoa.Kernel.checkDecl_complete

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.BidirSig S →
      ∃ fuel, Feijoa.Kernel.checkSig fuel S = .ok () :=
  @Feijoa.Kernel.checkSig_complete

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.BidirSig S → Feijoa.Rules.SigWf S :=
  @Feijoa.Kernel.BidirSig_sound

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Kernel.CanonSig S →
      ∃ fuel, Feijoa.Kernel.checkSig fuel S = .ok () :=
  @Feijoa.Kernel.canonSig_complete

example :
    Feijoa.Rules.HasType .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat :=
  Feijoa.Kernel.unannotated_beta_redex_hasType

example :
    ∀ (fuel : Nat),
      Feijoa.Kernel.checkType fuel .nil (d := 0) [] .nil (.fst (.pair .zero .zero)) .nat =
        .error .cannotInfer :=
  Feijoa.Kernel.unannotated_beta_redex_uncheckable

-- `D16` (Issue #4): declarative completeness of kernel conversion for β/projection/δ redexes inside `cPi` codes.
example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Γ : Feijoa.Syntax.Ctx d n}
      {l1 l2 : Feijoa.Syntax.Lvl} {a1 a2 cA : Feijoa.Syntax.Tm d n}
      {b1 b2 cB : Feijoa.Syntax.Tm d (n + 1)},
      Feijoa.Kernel.CodeBetaProjRed S l1 a1 cA →
      Feijoa.Kernel.CodeBetaProjRed S l1 a2 cA →
      Feijoa.Kernel.CodeBetaProjRed S l2 b1 cB →
      Feijoa.Kernel.CodeBetaProjRed S l2 b2 cB →
      ∃ fuel,
        Feijoa.Kernel.convTm fuel S [] Γ (.cPi a1 b1) (.cPi a2 b2) (.u (.lmax l1 l2)) = .ok true :=
  @Feijoa.Kernel.convTm_cPi_codeRed_complete

example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Γ : Feijoa.Syntax.Ctx d n}
      {l1 l2 : Feijoa.Syntax.Lvl} {a1 a2 cA : Feijoa.Syntax.Tm d n}
      {b1 b2 cB : Feijoa.Syntax.Tm d (n + 1)},
      Feijoa.Kernel.CodeBetaProjRed S l1 a1 cA →
      Feijoa.Kernel.CodeBetaProjRed S l1 a2 cA →
      Feijoa.Kernel.CodeBetaProjRed S l2 b1 cB →
      Feijoa.Kernel.CodeBetaProjRed S l2 b2 cB →
      ∃ fuel,
        Feijoa.Kernel.convTy fuel S [] Γ (.el (.cPi a1 b1)) (.el (.cPi a2 b2)) = .ok true :=
  @Feijoa.Kernel.convTy_el_cPi_codeRed_complete

#print axioms Feijoa.Kernel.whnfTy_mono
#print axioms Feijoa.Kernel.whnfTm_mono
#print axioms Feijoa.Kernel.convTy_mono
#print axioms Feijoa.Kernel.convTm_mono
#print axioms Feijoa.Kernel.checkSig_mono
#print axioms Feijoa.Kernel.evalNatLit_sound
#print axioms Feijoa.Kernel.evalNatLit_mono
#print axioms Feijoa.Kernel.checkDecl_complete
#print axioms Feijoa.Kernel.checkSig_complete
#print axioms Feijoa.Kernel.BidirSig_sound
#print axioms Feijoa.Kernel.canonSig_complete
#print axioms Feijoa.Kernel.unannotated_beta_redex_hasType
#print axioms Feijoa.Kernel.unannotated_beta_redex_uncheckable
#print axioms Feijoa.Kernel.convTm_cPi_codeRed_complete
#print axioms Feijoa.Kernel.convTy_el_cPi_codeRed_complete

/-! ## Fragment `F1`/`F2`/`F3` — Layer 4: Mathlib-Free Stratified Cubical PER Model, Consistency & Adequacy -/

example :
    ∃ l1 l2 : (Feijoa.Model.Psh.line Feijoa.Model.Psh.dim).obj 0, l1 ≠ l2 :=
  Feijoa.Model.pathLine_nontrivial

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S → Feijoa.Model.SigOk S S :=
  @Feijoa.Model.sigWf_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (t : Feijoa.Syntax.Tm 0 0), ¬ Feijoa.Rules.HasType S [] .nil t .empty :=
  @Feijoa.Model.consistency

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil .true .false .bool :=
  @Feijoa.Model.bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {m n : Nat},
        Feijoa.Rules.TmEq S (d := 0) [] .nil (Feijoa.Model.ofNat m) (Feijoa.Model.ofNat n) .nat →
        m = n :=
  @Feijoa.Model.nat_injective

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t : Feijoa.Syntax.Tm 0 0}, Feijoa.Rules.HasType S [] .nil t .bool →
        ∃ b : Bool, Feijoa.Model.EvalBool S t b :=
  @Feijoa.Model.adequacy_bool

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t : Feijoa.Syntax.Tm 0 0}, Feijoa.Rules.HasType S [] .nil t .nat →
        ∃ n : Nat, Feijoa.Model.EvalNat S t n :=
  @Feijoa.Model.adequacy_nat

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t u : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.TmEq S [] .nil t u .nat →
        ∃ n : Nat, Feijoa.Model.EvalNat S t n ∧ Feijoa.Model.EvalNat S u n :=
  @Feijoa.Model.adequacy_nat_eq

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S [] .nil p (.pathP .bool .true .false) :=
  @Feijoa.Model.path_bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {l1 l2 : Feijoa.Syntax.Lvl}, ¬ Feijoa.Syntax.Lvl.Eqv l1 l2 →
        ¬ Feijoa.Rules.TyEq S (d := 0) [] .nil (.u l1) (.u l2) :=
  @Feijoa.Model.universe_level_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
  @Feijoa.Model.path_empty_bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.HasType S [] .nil t (.list .nat) →
        ∃ xs : List Nat, Feijoa.Model.EvalListNat S t xs :=
  @Feijoa.Model.adequacy_list

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {t u : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.TmEq S [] .nil t u (.list .nat) →
        ∃ xs : List Nat, Feijoa.Model.EvalListNat S t xs ∧ Feijoa.Model.EvalListNat S u xs :=
  @Feijoa.Model.adequacy_list_eq

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {A : Feijoa.Syntax.Ty 0 0} {h t : Feijoa.Syntax.Tm 0 0},
        ¬ Feijoa.Rules.TmEq S [] .nil .nil (.cons h t) (.list A) :=
  @Feijoa.Model.list_nil_cons_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil (.plam (.loop (.var 0))) (.plam .base)
        (.pathP .s1 .base .base) :=
  @Feijoa.Model.circle_loop_ne_refl

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base)) :=
  @Feijoa.Model.circle_loop_refl_path_empty

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil .north .south (.susp .empty) :=
  @Feijoa.Model.susp_empty_north_ne_south

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil
        Feijoa.Model.s2Surf Feijoa.Model.s2SurfRefl Feijoa.Model.s2LoopTy :=
  @Feijoa.Model.susp_s1_surf_ne_refl

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP Feijoa.Model.s2LoopTy Feijoa.Model.s2Surf Feijoa.Model.s2SurfRefl) :=
  @Feijoa.Model.susp_s1_surf_refl_path_empty

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (t : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil t (.trunc .empty) :=
  @Feijoa.Model.trunc_empty_empty

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (f : Feijoa.Syntax.Tm 0 0),
        Feijoa.Rules.HasType S (d := 0) [] .nil f (.pi (.trunc .bool) .bool) →
        Feijoa.Rules.TmEq S (d := 0) [] .nil (.app f (.inTrunc .true)) .true .bool →
        Feijoa.Rules.TmEq S (d := 0) [] .nil (.app f (.inTrunc .false)) .false .bool →
        False :=
  @Feijoa.Model.trunc_no_choice_bool

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p (.id .bool .true .false) :=
  @Feijoa.Model.id_bool_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (q : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil q
          (.id (.id .s1 .base .base) (.idIn .cbot (.plam (.loop (.var 0)))) (.reflId .base)) :=
  @Feijoa.Model.id_s1_not_uip

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {A B : Feijoa.Syntax.Ty 0 0} {a b : Feijoa.Syntax.Tm 0 0},
        ¬ Feijoa.Rules.TmEq S [] .nil (.inl a) (.inr b) (.sum A B) :=
  @Feijoa.Model.sum_inl_inr_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (τ : Feijoa.Model.ObsTy) {t : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.HasType S [] .nil t τ.toTy →
        ∃ v : τ.Host, Feijoa.Model.EvalObs S τ t v :=
  @Feijoa.Model.adequacy_obs

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (τ : Feijoa.Model.ObsTy) {t u : Feijoa.Syntax.Tm 0 0},
        Feijoa.Rules.TmEq S [] .nil t u τ.toTy →
        ∃ v : τ.Host, Feijoa.Model.EvalObs S τ t v ∧ Feijoa.Model.EvalObs S τ u v :=
  @Feijoa.Model.adequacy_obs_eq

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ¬ Feijoa.Rules.TmEq S (d := 0) [] .nil (.quotIn .true) (.quotIn .false) (.quot .bool .empty) :=
  @Feijoa.Model.quot_empty_rel_disjoint

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP (Feijoa.Syntax.Ty.quot .nat Feijoa.Model.parityRelTy).dshift
            (.quotIn .zero) (.quotIn (.succ .zero))) :=
  @Feijoa.Model.quot_parity_zero_ne_one

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP
            (Feijoa.Syntax.Ty.pushout .unit .unit .empty (.lam .empty .tt) (.lam .empty .tt)).dshift
            (.inlP .tt) (.inrP .tt)) :=
  @Feijoa.Model.pushout_empty_inl_ne_inr

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ (p : Feijoa.Syntax.Tm 0 0),
        ¬ Feijoa.Rules.HasType S (d := 0) [] .nil p
          (.pathP
            (.pathP
              (Feijoa.Syntax.Ty.pushout .unit .unit .bool (.lam .bool .tt) (.lam .bool .tt)).dshift
              (.inlP .tt) (.inrP .tt))
            (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .true (.var 0)))
            (.plam (.glueP (.lam .bool .tt) (.lam .bool .tt) .false (.var 0)))) :=
  @Feijoa.Model.pushout_bool_loop_ne_refl

#print axioms Feijoa.Model.pathLine_nontrivial
#print axioms Feijoa.Model.sigWf_sound
#print axioms Feijoa.Model.consistency
#print axioms Feijoa.Model.bool_disjoint
#print axioms Feijoa.Model.nat_injective
#print axioms Feijoa.Model.adequacy_bool
#print axioms Feijoa.Model.adequacy_nat
#print axioms Feijoa.Model.adequacy_nat_eq
#print axioms Feijoa.Model.path_bool_disjoint
#print axioms Feijoa.Model.universe_level_disjoint
#print axioms Feijoa.Model.path_empty_bool_disjoint
#print axioms Feijoa.Model.adequacy_list
#print axioms Feijoa.Model.adequacy_list_eq
#print axioms Feijoa.Model.list_nil_cons_disjoint
#print axioms Feijoa.Model.circle_loop_ne_refl
#print axioms Feijoa.Model.circle_loop_refl_path_empty
#print axioms Feijoa.Model.susp_empty_north_ne_south
#print axioms Feijoa.Model.susp_s1_surf_ne_refl
#print axioms Feijoa.Model.susp_s1_surf_refl_path_empty
#print axioms Feijoa.Model.trunc_empty_empty
#print axioms Feijoa.Model.trunc_no_choice_bool
#print axioms Feijoa.Model.id_bool_disjoint
#print axioms Feijoa.Model.id_s1_not_uip
#print axioms Feijoa.Model.sum_inl_inr_disjoint
#print axioms Feijoa.Model.adequacy_obs
#print axioms Feijoa.Model.adequacy_obs_eq
#print axioms Feijoa.Model.quot_empty_rel_disjoint
#print axioms Feijoa.Model.quot_parity_zero_ne_one
#print axioms Feijoa.Model.pushout_empty_inl_ne_inr
#print axioms Feijoa.Model.pushout_bool_loop_ne_refl

/-! ## Fragment `F1`/`F2` — Layer 5: Directly Verified `V1` Front End -/

example :
    ∀ {toks : List Feijoa.Frontend.Tok} {m : Feijoa.Frontend.SModule},
      Feijoa.Frontend.parseModuleTokens toks = .ok m →
      Feijoa.Frontend.ParsesTokens toks m :=
  @Feijoa.Frontend.parseModuleTokens_sound

example :
    ∀ {cs : List Char} {m : Feijoa.Frontend.SModule},
      Feijoa.Frontend.parseChars cs = .ok m →
      Feijoa.Frontend.ParsesCharSource cs m :=
  @Feijoa.Frontend.parseChars_sound

example :
    ∀ {loadFuel : Nat} {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {mods : List Feijoa.Frontend.SModule},
      Feijoa.Frontend.loadModuleGraph loadFuel files root = .ok mods →
      Feijoa.Frontend.ModuleGraphValid files root mods :=
  @Feijoa.Frontend.loadModuleGraph_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkCharModules files root fuel = .ok report →
      Feijoa.Frontend.ModuleGraphValid files root report.modules ∧
      (∀ m ∈ report.modules, ∃ cs, files m.name = some cs ∧
        Feijoa.Frontend.ParsesCharSource cs m) ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.modules ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkCharModules_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkCharModules files root fuel = .ok report →
      (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
      (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
        cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
        cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) :=
  @Feijoa.Frontend.checkCharModules_syms_sound

#print axioms Feijoa.Frontend.parseModuleTokens_sound
#print axioms Feijoa.Frontend.parseChars_sound
#print axioms Feijoa.Frontend.loadModuleGraph_sound
#print axioms Feijoa.Frontend.checkCharModules_sound
#print axioms Feijoa.Frontend.checkCharModules_syms_sound

/-! ## `V2` Certifying Ergonomic Front End (`Feijoa.Frontend.V2`, ADR-15) -/

example :
    ∀ {mods : List Feijoa.Frontend.SModule} {fuel : Nat}
      {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkSModules mods fuel = .ok report →
      report.modules = mods ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls mods ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkSModules_sound

example :
    ∀ {fuel : Nat} {env env' : Feijoa.Frontend.V2.V2MetaEnv}
      {m2 : Feijoa.Frontend.V2.V2Module} {m1 : Feijoa.Frontend.SModule},
      Feijoa.Frontend.V2.checkV2ModMatches fuel env m2 m1 = .ok env' →
      Feijoa.Frontend.V2.V2ModMatches env m2 m1 env' :=
  @Feijoa.Frontend.V2.checkV2ModMatches_sound

example :
    ∀ {fuel : Nat} {env env' : Feijoa.Frontend.V2.V2MetaEnv}
      {ms2 : List Feijoa.Frontend.V2.V2Module} {ms1 : List Feijoa.Frontend.SModule},
      Feijoa.Frontend.V2.checkV2ModsMatches fuel env ms2 ms1 = .ok env' →
      Feijoa.Frontend.V2.V2ModsMatch env ms2 ms1 env' :=
  @Feijoa.Frontend.V2.checkV2ModsMatches_sound

example :
    ∀ {ctx : Feijoa.Frontend.V2.ValCtx} {e : Feijoa.Frontend.V2.V2Expr}
      {v1 : Feijoa.Frontend.SExpr}
      {rec? : Option Feijoa.Frontend.V2.RecBindInfo}
      {d2 : List (Feijoa.Frontend.Name × Nat)}
      {d1 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V1Tag)}
      {t2 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V2Slot)}
      {t1 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V1Tag)},
      ctx.tctx = t1.map Prod.fst →
      (∀ i, Feijoa.Frontend.V2.v2DimOccurs i e = true →
        Feijoa.Frontend.V2.resolveV1 d1 i = some (Feijoa.Frontend.V2.resolveV2Dim d2 i)) →
      (∀ y, Feijoa.Frontend.V2.v2VarFree y e = true →
        Feijoa.Frontend.V2.NameOk d1 t1 ctx.letEnv t2 y) →
      Feijoa.Frontend.V2.RecOptAligned ctx.recCtx rec? t2 t1 →
      Feijoa.Frontend.V2.V2Matches ctx e v1 →
      Feijoa.Frontend.V2.BindingPreserved rec? d2 d1 t2 t1 e v1 :=
  @Feijoa.Frontend.V2.v2Matches_preserves_binding

example :
    ∀ {fuel : Nat} {env env' : Feijoa.Frontend.V2.V2MetaEnv}
      {ms2 : List Feijoa.Frontend.V2.V2Module} {ms1 : List Feijoa.Frontend.SModule},
      Feijoa.Frontend.V2.checkV2ModsMatches fuel env ms2 ms1 = .ok env' →
      Feijoa.Frontend.V2.V2ModsBindingPreserved ms2 ms1 :=
  @Feijoa.Frontend.V2.checkV2ModsMatches_preserves_binding

-- Issue #98: core cubical typing and judgmental zeta-equivalence of the non-dependent shared `let` β-redex.
example :
    ∀ {S : Feijoa.Syntax.Sig} {d n : Nat} {Φ : Feijoa.Syntax.FaceCtx d}
      {Γ : Feijoa.Syntax.Ctx d n} {A B : Feijoa.Syntax.Ty d n}
      {b : Feijoa.Syntax.Tm d (n + 1)} {v : Feijoa.Syntax.Tm d n},
      Feijoa.Rules.TyWf S Φ Γ A →
      Feijoa.Rules.TyWf S Φ Γ B →
      Feijoa.Rules.HasType S Φ (.snoc Γ A) b B.tshift →
      Feijoa.Rules.HasType S Φ Γ v A →
      Feijoa.Rules.HasType S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) B ∧
        Feijoa.Rules.TmEq S Φ Γ (.app (.ann (.lam A b) (.pi A B.tshift)) v) (b.tsubst1 v) B :=
  @Feijoa.Frontend.V2.letBetaAnn_tmEq_zeta

-- Issue #98 (`PLAN.md` item 3): certifying `V2` validator acceptance and binding preservation for `letBetaAnn`.
example :
    ∀ {fuel : Nat} {ctx : Feijoa.Frontend.V2.ValCtx} {x : Feijoa.Frontend.Name}
      {ty? : Option Feijoa.Frontend.V2.V2Expr} {e body : Feijoa.Frontend.V2.V2Expr}
      {A' body' B' e' : Feijoa.Frontend.SExpr}
      {rec? : Option Feijoa.Frontend.V2.RecBindInfo}
      {d2 : List (Feijoa.Frontend.Name × Nat)}
      {d1 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V1Tag)}
      {t2 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V2Slot)}
      {t1 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V1Tag)},
      Feijoa.Frontend.V2.checkOpt (Feijoa.Frontend.V2.checkV2Matches fuel) ctx ty? A' = true →
      Feijoa.Frontend.V2.checkV2Matches fuel ctx e e' = true →
      Feijoa.Frontend.V2.checkV2Matches fuel (ctx.bindVar x) body body' = true →
      ctx.tctx = t1.map Prod.fst →
      (∀ i, Feijoa.Frontend.V2.v2DimOccurs i (.letIn x ty? e body) = true →
        Feijoa.Frontend.V2.resolveV1 d1 i = some (Feijoa.Frontend.V2.resolveV2Dim d2 i)) →
      (∀ y, Feijoa.Frontend.V2.v2VarFree y (.letIn x ty? e body) = true →
        Feijoa.Frontend.V2.NameOk d1 t1 ctx.letEnv t2 y) →
      Feijoa.Frontend.V2.RecOptAligned ctx.recCtx rec? t2 t1 →
      Feijoa.Frontend.V2.checkV2Matches (fuel + 1) ctx (.letIn x ty? e body)
          (.app (.ann (.lam x A' body') B') e') = true ∧
        Feijoa.Frontend.V2.BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? e body)
          (.app (.ann (.lam x A' body') B') e') :=
  @Feijoa.Frontend.V2.checkV2Matches_letBetaAnn_preserves_binding

-- Issue #252: `v2DimOccurs` prunes α-bound dimension binders and `letEnvBindDim` blocks iff free.
example :
    ∀ (i x : Feijoa.Frontend.Name)
      (u A a0 a1 b l sc : Feijoa.Frontend.V2.V2Expr)
      (m? : Option (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V2Expr))
      (r r' : Feijoa.Frontend.SDim) (rhs : Feijoa.Frontend.V2.V2Expr)
      (rc? : Option Feijoa.Frontend.V2.RecCtx)
      (env : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.LetSlot)),
      Feijoa.Frontend.V2.v2DimOccurs i (.plam i u) = false ∧
      (Feijoa.Frontend.V2.v2DimOccurs i a0 = false →
        Feijoa.Frontend.V2.v2DimOccurs i a1 = false →
        Feijoa.Frontend.V2.v2DimOccurs i (.pathP i A a0 a1) = false) ∧
      (Feijoa.Frontend.V2.sDimHasVar i r = false →
        Feijoa.Frontend.V2.sDimHasVar i r' = false →
        Feijoa.Frontend.V2.v2DimOccurs i b = false →
        Feijoa.Frontend.V2.v2DimOccurs i (.coe i A r r' b) = false) ∧
      (Feijoa.Frontend.V2.v2DimOccurs i sc = false →
        Feijoa.Frontend.V2.v2MotiveDimOccurs i m? = false →
        Feijoa.Frontend.V2.v2DimOccurs i b = false →
        Feijoa.Frontend.V2.v2DimOccurs i (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) = false) ∧
      (Feijoa.Frontend.V2.v2DimOccurs i rhs = false →
        Feijoa.Frontend.V2.letEnvBindDim i ((x, .zeta rhs rc?) :: env) =
          (x, .zeta rhs rc?) :: Feijoa.Frontend.V2.letEnvBindDim i env) ∧
      (Feijoa.Frontend.V2.v2DimOccurs i rhs = true →
        Feijoa.Frontend.V2.letEnvBindDim i ((x, .zeta rhs rc?) :: env) =
          (x, .blocked) :: Feijoa.Frontend.V2.letEnvBindDim i env) :=
  @Feijoa.Frontend.V2.v2DimOccurs_bound_self

-- Issue #252: certifying `V2` validator acceptance and binding preservation for zeta-`let` binding `<i> u` under outer `<i>`.
example :
    ∀ {fuel : Nat} {ctx : Feijoa.Frontend.V2.ValCtx} {x i : Feijoa.Frontend.Name}
      {ty? : Option Feijoa.Frontend.V2.V2Expr} {u body : Feijoa.Frontend.V2.V2Expr}
      {body' : Feijoa.Frontend.SExpr}
      {rec? : Option Feijoa.Frontend.V2.RecBindInfo}
      {d2 : List (Feijoa.Frontend.Name × Nat)}
      {d1 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V1Tag)}
      {t2 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V2Slot)}
      {t1 : List (Feijoa.Frontend.Name × Feijoa.Frontend.V2.V1Tag)},
      Feijoa.Frontend.V2.v2OptDimOccurs i ty? = false →
      Feijoa.Frontend.V2.v2VarFree x body = true →
      Feijoa.Frontend.V2.checkV2Matches fuel
        { ctx with
          letEnv := (x, .zeta (Feijoa.Frontend.V2.letRhsExpr ty? (.plam i u)) ctx.recCtx) ::
            Feijoa.Frontend.V2.letEnvBindDim i ctx.letEnv
          recCtx := Feijoa.Frontend.V2.clearRecOn x ctx.recCtx }
        body body' = true →
      ctx.tctx = t1.map Prod.fst →
      (∀ j, Feijoa.Frontend.V2.v2DimOccurs j (.letIn x ty? (.plam i u) (.plam i body)) = true →
        Feijoa.Frontend.V2.resolveV1 d1 j = some (Feijoa.Frontend.V2.resolveV2Dim d2 j)) →
      (∀ y, Feijoa.Frontend.V2.v2VarFree y (.letIn x ty? (.plam i u) (.plam i body)) = true →
        Feijoa.Frontend.V2.NameOk d1 t1 ctx.letEnv t2 y) →
      Feijoa.Frontend.V2.RecOptAligned ctx.recCtx rec? t2 t1 →
      Feijoa.Frontend.V2.checkV2Matches (fuel + 2) ctx (.letIn x ty? (.plam i u) (.plam i body))
          (.plam i body') = true ∧
        Feijoa.Frontend.V2.BindingPreserved rec? d2 d1 t2 t1 (.letIn x ty? (.plam i u) (.plam i body))
          (.plam i body') :=
  @Feijoa.Frontend.V2.checkV2Matches_letZeta_boundDim_preserves_binding

example :
    ∀ {fuel : Nat} {v2Mods : List Feijoa.Frontend.V2.V2Module}
      {v1Mods : List Feijoa.Frontend.SModule}
      {env : Feijoa.Frontend.V2.V2MetaEnv} {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.V2.checkV2ValidatedModules fuel v2Mods v1Mods = .ok (env, report) →
      Feijoa.Frontend.V2.V2ModsMatch [] v2Mods v1Mods env ∧
      report.modules = v1Mods ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls v1Mods ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ v1Mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.V2.checkV2ValidatedModules_sound

example :
    ∀ {fuel : Nat} {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {mods : List Feijoa.Frontend.V2.V2Module},
      Feijoa.Frontend.V2.loadV2ModuleGraph fuel files root = .ok mods →
      Feijoa.Frontend.V2.V2ModuleGraphValid files root mods ∧
      (∀ m ∈ mods, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.V2.ParsesV2CharSource cs m) :=
  @Feijoa.Frontend.V2.loadV2ModuleGraph_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.Frontend.V2.checkV2CharModules files root fuel = .ok report →
      Feijoa.Frontend.V2.V2ModuleGraphValid files root report.v2Modules ∧
      (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.V2.ParsesV2CharSource cs m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
      (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.v1Report.modules ∧
       report.v1Report.sig.len = report.v1Report.decls.length) ∧
      (∀ cd ∈ report.v1Report.decls,
        report.v1Report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.v1Report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
       ∀ cd ∈ report.v1Report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.v1Report.ledger cd.declId) :=
  @Feijoa.Frontend.V2.checkV2CharModules_sound

example :
    ∀ {pref suffix : List Feijoa.Frontend.SModule} {stPref : Feijoa.Frontend.CheckState}
      {fuel : Nat} {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState pref = .ok stPref →
      Feijoa.Frontend.checkSModulesFrom pref suffix stPref fuel = .ok report →
      Feijoa.Frontend.checkSModules (pref ++ suffix) fuel = .ok report ∧
      report.modules = pref ++ suffix ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls (pref ++ suffix) ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ pref ++ suffix, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkSModules_resume_sound

example :
    ∀ {deps : List Feijoa.Frontend.SModule} {m : Feijoa.Frontend.SModule}
      {prefDecls tailDecls : List Feijoa.Frontend.SDecl}
      {stDeps stDecls : Feijoa.Frontend.CheckState}
      {fuel : Nat} {report : Feijoa.Frontend.CheckCharReport},
      m.decls = prefDecls ++ tailDecls →
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState deps = .ok stDeps →
      Feijoa.Frontend.checkModDecls fuel m.name (m.imports.map Prod.snd) stDeps prefDecls = .ok stDecls →
      Feijoa.Frontend.checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel = .ok report →
      Feijoa.Frontend.checkSModules (deps ++ [m]) fuel = .ok report ∧
      report.modules = deps ++ [m] ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls (deps ++ [m]) ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m' ∈ deps ++ [m], m'.name = cd.mod ∧ cd.impMods = m'.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.Frontend.checkDeclPrefix_resume_sound

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.Frontend.V2.checkV2CharModulesWithHints files hints root fuel = .ok report →
      Feijoa.Frontend.V2.V2ModuleGraphValid files root report.v2Modules ∧
      (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.V2.ParsesV2CharSource cs m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
      (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.v1Report.modules ∧
       report.v1Report.sig.len = report.v1Report.decls.length) ∧
      (∀ cd ∈ report.v1Report.decls,
        report.v1Report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.v1Report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
       ∀ cd ∈ report.v1Report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.v1Report.ledger cd.declId) :=
  @Feijoa.Frontend.V2.checkV2CharModulesWithHints_sound

-- The strict hint-assisted checker. `feijoa check --cache-dir` ran it until 2026-12-04; it now runs
-- `checkV2Files` (issues #154, #225), and the trusted checker's agreement theorems refer to this one.
example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.Frontend.V2.checkV2CharModulesWithHintsStrict files hints root fuel = .ok report →
      Feijoa.Frontend.V2.V2ModuleGraphValid files root report.v2Modules ∧
      (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.V2.ParsesV2CharSource cs m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
      (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.v1Report.modules ∧
       report.v1Report.sig.len = report.v1Report.decls.length) ∧
      (∀ cd ∈ report.v1Report.decls,
        report.v1Report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.v1Report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
       ∀ cd ∈ report.v1Report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.v1Report.ledger cd.declId) :=
  @Feijoa.Frontend.V2.checkV2CharModulesWithHintsStrict_sound

#print axioms Feijoa.Frontend.checkSModules_sound
#print axioms Feijoa.Frontend.checkSModules_resume_sound
#print axioms Feijoa.Frontend.checkDeclPrefix_resume_sound
#print axioms Feijoa.Frontend.V2.loadV2ModuleGraph_sound
#print axioms Feijoa.Frontend.V2.checkV2ModMatches_sound
#print axioms Feijoa.Frontend.V2.checkV2ModsMatches_sound
#print axioms Feijoa.Frontend.V2.v2Matches_preserves_binding
#print axioms Feijoa.Frontend.V2.checkV2ModsMatches_preserves_binding
#print axioms Feijoa.Frontend.V2.letBetaAnn_tmEq_zeta
#print axioms Feijoa.Frontend.V2.checkV2Matches_letBetaAnn_preserves_binding
#print axioms Feijoa.Frontend.V2.v2DimOccurs_bound_self
#print axioms Feijoa.Frontend.V2.checkV2Matches_letZeta_boundDim_preserves_binding
#print axioms Feijoa.Frontend.V2.checkV2ValidatedModules_sound
#print axioms Feijoa.Frontend.V2.checkV2CharModules_sound
#print axioms Feijoa.Frontend.V2.checkV2CharModulesWithHints_sound
#print axioms Feijoa.Frontend.V2.checkV2CharModulesWithHintsStrict_sound

/-! ## Fragment `F1`/`F2`/`F3` — Layer 6: Verified Program Extraction (`CoreIR`, Residualizer & JSON Codec) -/

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool} {A : Feijoa.Syntax.Ty 0 0}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨A, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        Feijoa.Extract.ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) :=
  @Feijoa.Extract.extractToIRWith_sound_erased

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {A : Feijoa.Syntax.Ty 0 0}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨A, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIR fuel S entry = .ok prog →
        Feijoa.Extract.ExtRel S A (.const entry []) (some prog.sig.toIRTy) (prog.ir.eval ()) :=
  @Feijoa.Extract.extractToIR_sound_erased

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool} {es : Feijoa.Extract.ExportSig}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        ∃ (hSigEq : prog.sig = es),
          ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
            (xs_src : Feijoa.Extract.SrcArgs es.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (v_src : Feijoa.Syntax.Tm 0 0),
              Feijoa.Extract.BigEval S es.output
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) v_src ∧
              Feijoa.Rules.TmEq S [] .nil
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
              Feijoa.Extract.Rep es.output v_src
                (Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
  @Feijoa.Extract.extractWith_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {es : Feijoa.Extract.ExportSig}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIR fuel S entry = .ok prog →
        ∃ (hSigEq : prog.sig = es),
          ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
            (xs_src : Feijoa.Extract.SrcArgs es.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (v_src : Feijoa.Syntax.Tm 0 0),
              Feijoa.Extract.BigEval S es.output
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) v_src ∧
              Feijoa.Rules.TmEq S [] .nil
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) v_src es.output.toTy ∧
              Feijoa.Extract.Rep es.output v_src
                (Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
  @Feijoa.Extract.extract_sound

example :
    ∀ {S : Feijoa.Syntax.Sig}, Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool} {A : Feijoa.Syntax.Ty 0 0}
        {body : Feijoa.Syntax.Tm 0 0} {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨A, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        prog.hasErasedInputPreconds = false →
        ∀ (xs_host : Feijoa.Extract.HostArgs prog.sig.inputs)
          (xs_src : Feijoa.Extract.SrcArgs prog.sig.inputs),
          Feijoa.Extract.RepArgs xs_src xs_host →
          ∃ (t_res : Feijoa.Syntax.Tm 0 0) (B_out : Feijoa.Syntax.Ty 0 0) (sh_out : Feijoa.Extract.EShape),
            Feijoa.Extract.ApplyNoPrecond (.const entry []) xs_src t_res ∧
            sh_out.hasErasedInput = false ∧
            sh_out.toIR = some prog.sig.output.toIR ∧
            Feijoa.Extract.ExtRelSh S B_out t_res sh_out (some prog.sig.output.toIR)
              (Feijoa.Extract.evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) xs_host) :=
  @Feijoa.Extract.extractToIRWith_noPreconds_sound

example :
    ∀ (D : Feijoa.Extract.DataTy) (v : Feijoa.Extract.HostTy D),
      Feijoa.Extract.decodeJsonChars D (Feijoa.Extract.encodeJsonChars D v) = .ok v :=
  @Feijoa.Extract.decodeJsonChars_encodeJsonChars

example :
    ∀ (ins : List Feijoa.Extract.DataTy) (vs : Feijoa.Extract.HostArgs ins),
      Feijoa.Extract.decodeArgsChars ins (Feijoa.Extract.encodeArgsChars ins vs) = .ok vs :=
  @Feijoa.Extract.decodeArgsChars_encodeArgsChars

#print axioms Feijoa.Extract.extractToIRWith_sound_erased
#print axioms Feijoa.Extract.extractToIR_sound_erased
#print axioms Feijoa.Extract.extractWith_sound
#print axioms Feijoa.Extract.extract_sound
#print axioms Feijoa.Extract.extractToIRWith_noPreconds_sound
#print axioms Feijoa.Extract.decodeJsonChars_encodeJsonChars
#print axioms Feijoa.Extract.decodeArgsChars_encodeArgsChars

/-! ## Fragment `F1`/`F2`/`F3` — Layer 7: Top-Level `String` File-Checking & Extraction CLI Boundary (ADR-05) -/

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {fuel : Nat}
      {report : Feijoa.Frontend.CheckCharReport},
      Feijoa.CLI.checkFiles files root fuel = .ok report →
      Feijoa.Frontend.ModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) report.modules ∧
      (∀ m ∈ report.modules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.ParsesCharSource src.toList m) ∧
      (report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.modules ∧
       report.sig.len = report.decls.length) ∧
      (∀ cd ∈ report.decls,
        report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
       ∀ cd ∈ report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId) :=
  @Feijoa.CLI.checkFiles_sound

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.CLI.checkV2Files files root fuel = .ok report →
      Feijoa.Frontend.V2.V2ModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) report.v2Modules ∧
      (∀ m ∈ report.v2Modules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.V2.ParsesV2CharSource src.toList m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
      (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.v1Report.modules ∧
       report.v1Report.sig.len = report.v1Report.decls.length) ∧
      (∀ cd ∈ report.v1Report.decls,
        report.v1Report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.v1Report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
       ∀ cd ∈ report.v1Report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.v1Report.ledger cd.declId) :=
  @Feijoa.CLI.checkV2Files_sound

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {entry : String}
      {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
      {out : Feijoa.CLI.ExtractFileOutput},
      Feijoa.CLI.extractFromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out →
      Feijoa.Frontend.ModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) out.report.modules ∧
      (∀ m ∈ out.report.modules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.ParsesCharSource src.toList m) ∧
      Feijoa.Rules.SigWf out.report.sig ∧
      out.entryDecl ∈ out.report.decls ∧
      Feijoa.CLI.parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
      out.report.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
      Feijoa.Extract.ExtRel out.report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
        (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
      (allowErasedAssumptions = false → out.entryDecl.assumptions = []) ∧
      (out.hasErasedInputPreconds = out.prog.hasErasedInputPreconds ∧
        (out.hasErasedInputPreconds = false →
          ∀ (xs_host : Feijoa.Extract.HostArgs out.prog.sig.inputs)
            (xs_src : Feijoa.Extract.SrcArgs out.prog.sig.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (t_res : Feijoa.Syntax.Tm 0 0) (B_out : Feijoa.Syntax.Ty 0 0) (sh_out : Feijoa.Extract.EShape),
              Feijoa.Extract.ApplyNoPrecond (.const out.entryDecl.declId []) xs_src t_res ∧
              sh_out.hasErasedInput = false ∧
              sh_out.toIR = some out.prog.sig.output.toIR ∧
              Feijoa.Extract.ExtRelSh out.report.sig B_out t_res sh_out (some out.prog.sig.output.toIR)
                (Feijoa.Extract.evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) xs_host))) ∧
      out.leanSource = Feijoa.Extract.emitLeanModuleWith
        { entry := entry
          assumptions := out.assumptions
          hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog :=
  @Feijoa.CLI.extractFromFiles_sound

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {entry : String}
      {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
      {out : Feijoa.CLI.ExtractV2FileOutput},
      Feijoa.CLI.extractV2FromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out →
      Feijoa.Frontend.V2.V2ModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) out.v2Report.v2Modules ∧
      (∀ m ∈ out.v2Report.v2Modules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.V2.ParsesV2CharSource src.toList m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] out.v2Report.v2Modules out.v2Report.v1Report.modules out.v2Report.metaEnv ∧
      Feijoa.Rules.SigWf out.v2Report.v1Report.sig ∧
      out.entryDecl ∈ out.v2Report.v1Report.decls ∧
      Feijoa.CLI.parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
      out.v2Report.v1Report.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
      Feijoa.Extract.ExtRel out.v2Report.v1Report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
        (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
      (allowErasedAssumptions = false → out.entryDecl.assumptions = []) ∧
      (out.hasErasedInputPreconds = out.prog.hasErasedInputPreconds ∧
        (out.hasErasedInputPreconds = false →
          ∀ (xs_host : Feijoa.Extract.HostArgs out.prog.sig.inputs)
            (xs_src : Feijoa.Extract.SrcArgs out.prog.sig.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            ∃ (t_res : Feijoa.Syntax.Tm 0 0) (B_out : Feijoa.Syntax.Ty 0 0) (sh_out : Feijoa.Extract.EShape),
              Feijoa.Extract.ApplyNoPrecond (.const out.entryDecl.declId []) xs_src t_res ∧
              sh_out.hasErasedInput = false ∧
              sh_out.toIR = some out.prog.sig.output.toIR ∧
              Feijoa.Extract.ExtRelSh out.v2Report.v1Report.sig B_out t_res sh_out (some out.prog.sig.output.toIR)
                (Feijoa.Extract.evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) xs_host))) ∧
      out.leanSource = Feijoa.Extract.emitLeanModuleWith
        { entry := entry
          assumptions := out.assumptions
          hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog :=
  @Feijoa.CLI.extractV2FromFiles_sound

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {root : Feijoa.CLI.ModulePath} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.CLI.checkV2FilesWithHintsStrict files hints root fuel = .ok report →
      Feijoa.Frontend.V2.V2ModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) report.v2Modules ∧
      (∀ m ∈ report.v2Modules, ∃ cs, Feijoa.CLI.filesToCharMap files m.name = some cs ∧
        Feijoa.Frontend.V2.ParsesV2CharSource cs m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
      (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) =
        Feijoa.Frontend.allSourceDecls report.v1Report.modules ∧
       report.v1Report.sig.len = report.v1Report.decls.length) ∧
      (∀ cd ∈ report.v1Report.decls,
        report.v1Report.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf report.v1Report.sig ∧
      (Feijoa.Frontend.AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
       ∀ cd ∈ report.v1Report.decls,
         cd.assumptions = Feijoa.Frontend.lookupAssumptions report.v1Report.ledger cd.declId) :=
  @Feijoa.CLI.checkV2FilesWithHintsStrict_sound

-- `feijoa check --trust-cache` (issue #57, ADR-16). There is no soundness theorem for the trusted
-- checker; these pins state what holds instead: it returns exactly the verified checker's report
-- whenever that one accepts, and with nothing trusted it is the verified checker.
example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {trusted : Feijoa.Frontend.ModName → Bool} {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.Frontend.V2.checkV2CharModulesWithHintsStrict files hints root fuel = .ok report →
      Feijoa.CLI.checkV2CharModulesTrusted files hints trusted root fuel = .ok report :=
  @Feijoa.CLI.checkV2CharModulesTrusted_agrees

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {trusted : Feijoa.Frontend.ModName → Bool} {root : Feijoa.Frontend.ModName} {fuel : Nat},
      (∀ m, trusted m = false) →
      Feijoa.CLI.checkV2CharModulesTrusted files hints trusted root fuel =
        Feijoa.Frontend.V2.checkV2CharModulesWithHintsStrict files hints root fuel :=
  @Feijoa.CLI.checkV2CharModulesTrusted_untrusted

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {trusted : Feijoa.Frontend.ModName → Bool} {root : Feijoa.CLI.ModulePath} {fuel : Nat}
      {report : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.CLI.checkV2FilesWithHintsStrict files hints root fuel = .ok report →
      Feijoa.CLI.checkV2FilesTrusted files hints trusted root fuel = .ok report :=
  @Feijoa.CLI.checkV2FilesTrusted_agrees

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {hints : Feijoa.Frontend.ModName → Option Feijoa.Frontend.SModule}
      {trusted : Feijoa.Frontend.ModName → Bool} {root : Feijoa.CLI.ModulePath} {fuel : Nat},
      (∀ m, trusted m = false) →
      Feijoa.CLI.checkV2FilesTrusted files hints trusted root fuel =
        Feijoa.CLI.checkV2FilesWithHintsStrict files hints root fuel :=
  @Feijoa.CLI.checkV2FilesTrusted_untrusted

#print axioms Feijoa.CLI.checkV2CharModulesTrusted_agrees
#print axioms Feijoa.CLI.checkV2CharModulesTrusted_untrusted
#print axioms Feijoa.CLI.checkV2FilesTrusted_agrees
#print axioms Feijoa.CLI.checkV2FilesTrusted_untrusted
#print axioms Feijoa.CLI.checkFiles_sound
#print axioms Feijoa.CLI.checkV2FilesWithHintsStrict_sound
#print axioms Feijoa.CLI.checkV2Files_sound
#print axioms Feijoa.CLI.extractFromFiles_sound
#print axioms Feijoa.CLI.extractV2FromFiles_sound

-- Issue #204: every exit of `feijoa check` goes through `CheckOutcome.exitCode`, whose codes are
-- exactly the documented ones (`docs/testing.md` §2).
example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 0 ↔ o = .accepted :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_zero_iff

example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 1 ↔ o = .rejected :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_one_iff

example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 2 ↔ o = .usageError ∨ o = .ioError :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_two_iff

example : ∀ (o : Feijoa.CLI.CheckOutcome), o.exitCode = 3 ↔ o = .resourceLimit :=
  Feijoa.CLI.CheckOutcome.exitCode_eq_three_iff

example :
    ∀ (d : Feijoa.CLI.Diagnostic), d.severity = .error →
      (Feijoa.CLI.CheckOutcome.ofDiag d).exitCode = d.exitCode :=
  Feijoa.CLI.CheckOutcome.ofDiag_exitCode

#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_zero_iff
#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_one_iff
#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_two_iff
#print axioms Feijoa.CLI.CheckOutcome.exitCode_eq_three_iff
#print axioms Feijoa.CLI.CheckOutcome.ofDiag_exitCode

/-! ## Fragment `F2` — Layer 1: Cartesian Cofibrations & Entailment Decider (`Feijoa.Kernel.Cof`) -/

example :
    ∀ {d : Nat} (θ : Feijoa.Rules.DimUnifier d) (C : List (Feijoa.Rules.DimEqn d)),
      (Feijoa.Rules.cofSolveFast θ C).map Feijoa.Rules.DimUnifier.toDSub =
        Feijoa.Rules.cofSolve θ.toDSub C :=
  @Feijoa.Rules.cofSolveFast_map_toDSub

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.entailsFast d Φ a = Feijoa.Kernel.entailsSpec d Φ a :=
  @Feijoa.Kernel.entailsFast_eq

example :
    ∀ {d : Nat} (Ds : List (List (List (Feijoa.Rules.DimEqn d)))),
      Feijoa.Kernel.consistentChoices Ds =
        (Feijoa.Kernel.choices Ds).filter fun C =>
          (Feijoa.Kernel.cofSolve Feijoa.Syntax.DSub.id C).isSome :=
  @Feijoa.Kernel.consistentChoices_eq

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d),
      Feijoa.Kernel.faceSubsts d Φ =
        (Feijoa.Kernel.consistentChoices (Φ.map Feijoa.Kernel.cofNf)).filterMap
          (Feijoa.Kernel.cofSolve Feijoa.Syntax.DSub.id) :=
  @Feijoa.Rules.faceSubsts_eq

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.entailsDec d Φ a = true → Feijoa.Rules.CofEntails Φ a :=
  @Feijoa.Kernel.entailsDec_sound

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Rules.CofEntails Φ a → Feijoa.Kernel.entailsDec d Φ a = true :=
  @Feijoa.Kernel.entailsDec_complete

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.CofModels Φ a ↔ Feijoa.Rules.CofEntails Φ a :=
  @Feijoa.Kernel.models_iff_entails

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a b : Feijoa.Syntax.Cof d),
      Feijoa.Kernel.cofEqDec d Φ a b = true → Feijoa.Rules.CofEq Φ a b :=
  @Feijoa.Kernel.cofEqDec_sound

example :
    ∀ {d : Nat} (Φ : Feijoa.Syntax.FaceCtx d) (a b : Feijoa.Syntax.Cof d),
      Feijoa.Rules.CofEq Φ a b → Feijoa.Kernel.cofEqDec d Φ a b = true :=
  @Feijoa.Kernel.cofEqDec_complete

#print axioms Feijoa.Rules.cofSolveFast_map_toDSub
#print axioms Feijoa.Kernel.entailsFast_eq
#print axioms Feijoa.Kernel.consistentChoices_eq
#print axioms Feijoa.Rules.faceSubsts_eq
#print axioms Feijoa.Kernel.entailsDec_sound
#print axioms Feijoa.Kernel.entailsDec_complete
#print axioms Feijoa.Kernel.models_iff_entails
#print axioms Feijoa.Kernel.cofEqDec_sound
#print axioms Feijoa.Kernel.cofEqDec_complete

/-! ## End-to-End Semantic Extraction Bridge (`Feijoa.Bridge`, `M9.4`) -/

example :
    ∀ {S : Feijoa.Syntax.Sig},
      Feijoa.Rules.AssumptionFree S → Feijoa.Rules.SigWf S →
      ∀ {fuel : Nat} {entry : Feijoa.Syntax.DeclId} {liftBool : Bool}
        {es : Feijoa.Extract.ExportSig} {body : Feijoa.Syntax.Tm 0 0}
        {prog : Feijoa.Extract.ExtractedProg},
        S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
        Feijoa.Extract.extractToIRWith fuel S entry liftBool = .ok prog →
        ∃ (hSigEq : prog.sig = es),
          ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
            (xs_src : Feijoa.Extract.SrcArgs es.inputs),
            Feijoa.Extract.RepArgs xs_src xs_host →
            let outHost :=
              Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host
            Feijoa.Model.EvalObs S (Feijoa.Bridge.dataTyToObs es.output)
              (Feijoa.Extract.applyArgs (.const entry []) xs_src)
              (Feijoa.Bridge.hostToObs es.output outHost) ∧
            ∀ (w : (Feijoa.Bridge.dataTyToObs es.output).Host),
              Feijoa.Model.EvalObs S (Feijoa.Bridge.dataTyToObs es.output)
                (Feijoa.Extract.applyArgs (.const entry []) xs_src) w →
              w = Feijoa.Bridge.hostToObs es.output outHost :=
  @Feijoa.Bridge.extractWith_semantic_adequacy

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)}
      {root : Feijoa.Frontend.ModName} {fuel : Nat}
      {rep : Feijoa.Frontend.V2.CheckV2Report}
      {entry : Feijoa.Syntax.DeclId} {liftBool : Bool}
      {es : Feijoa.Extract.ExportSig} {body : Feijoa.Syntax.Tm 0 0}
      {prog : Feijoa.Extract.ExtractedProg},
      Feijoa.Frontend.V2.checkV2CharModules files root fuel = .ok rep →
      Feijoa.Rules.AssumptionFree rep.v1Report.sig →
      rep.v1Report.sig.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩ →
      Feijoa.Extract.extractToIRWith fuel rep.v1Report.sig entry liftBool = .ok prog →
      Feijoa.Frontend.V2.V2ModuleGraphValid files root rep.v2Modules ∧
      (∀ m ∈ rep.v2Modules, ∃ cs, files m.name = some cs ∧
        Feijoa.Frontend.V2.ParsesV2CharSource cs m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] rep.v2Modules rep.v1Report.modules rep.metaEnv ∧
      Feijoa.Rules.SigWf rep.v1Report.sig ∧
      ∃ (hSigEq : prog.sig = es),
        ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
          (xs_src : Feijoa.Extract.SrcArgs es.inputs),
          Feijoa.Extract.RepArgs xs_src xs_host →
          let outHost :=
            Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host
          Feijoa.Model.EvalObs rep.v1Report.sig (Feijoa.Bridge.dataTyToObs es.output)
            (Feijoa.Extract.applyArgs (.const entry []) xs_src)
            (Feijoa.Bridge.hostToObs es.output outHost) ∧
          ∀ (w : (Feijoa.Bridge.dataTyToObs es.output).Host),
            Feijoa.Model.EvalObs rep.v1Report.sig (Feijoa.Bridge.dataTyToObs es.output)
              (Feijoa.Extract.applyArgs (.const entry []) xs_src) w →
            w = Feijoa.Bridge.hostToObs es.output outHost :=
  @Feijoa.Bridge.extractV2CharModules_semantic_adequacy

example :
    ∀ {files : Feijoa.CLI.ModulePath → Option String}
      {root : Feijoa.CLI.ModulePath} {entry : String}
      {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
      {es : Feijoa.Extract.ExportSig} {out : Feijoa.CLI.ExtractV2FileOutput},
      Feijoa.CLI.extractV2FromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out →
      Feijoa.Rules.AssumptionFree out.v2Report.v1Report.sig →
      out.entryDecl.core.ty = es.toCoreTy →
      Feijoa.Frontend.V2.V2ModuleGraphValid (Feijoa.CLI.filesToCharMap files)
        (Feijoa.CLI.pathToModName root) out.v2Report.v2Modules ∧
      (∀ m ∈ out.v2Report.v2Modules, ∃ src, files (Feijoa.CLI.modNameToPath m.name) = some src ∧
        Feijoa.Frontend.V2.ParsesV2CharSource src.toList m) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] out.v2Report.v2Modules out.v2Report.v1Report.modules out.v2Report.metaEnv ∧
      Feijoa.Rules.SigWf out.v2Report.v1Report.sig ∧
      Feijoa.CLI.parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
      out.leanSource = Feijoa.Extract.emitLeanModuleWith
        { entry := entry
          assumptions := out.assumptions
          hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog ∧
      ∃ (hSigEq : out.prog.sig = es),
        ∀ (xs_host : Feijoa.Extract.HostArgs es.inputs)
          (xs_src : Feijoa.Extract.SrcArgs es.inputs),
          Feijoa.Extract.RepArgs xs_src xs_host →
          let outHost :=
            Feijoa.Extract.evalArgs es.inputs es.output ((hSigEq ▸ out.prog.ir).eval ()) xs_host
          Feijoa.Model.EvalObs out.v2Report.v1Report.sig (Feijoa.Bridge.dataTyToObs es.output)
            (Feijoa.Extract.applyArgs (.const out.entryDecl.declId []) xs_src)
            (Feijoa.Bridge.hostToObs es.output outHost) ∧
          ∀ (w : (Feijoa.Bridge.dataTyToObs es.output).Host),
            Feijoa.Model.EvalObs out.v2Report.v1Report.sig (Feijoa.Bridge.dataTyToObs es.output)
              (Feijoa.Extract.applyArgs (.const out.entryDecl.declId []) xs_src) w →
            w = Feijoa.Bridge.hostToObs es.output outHost :=
  @Feijoa.Bridge.extractV2FromFiles_semantic_adequacy

#print axioms Feijoa.Bridge.extractWith_semantic_adequacy
#print axioms Feijoa.Bridge.extractV2CharModules_semantic_adequacy
#print axioms Feijoa.Bridge.extractV2FromFiles_semantic_adequacy

/-! ## LSP Protocol, Cursor Lexing & Module-Header Specifications (Issues #24, #25, #29) -/

example :
    ∀ (s : String),
      Feijoa.LSP.percentDecode (Feijoa.LSP.percentEncodePath s) = s :=
  @Feijoa.LSP.percentDecode_percentEncodePath

example :
    ∀ (p : System.FilePath),
      p.toString.startsWith "/" = true →
      Feijoa.LSP.uriToFilePath (Feijoa.LSP.filePathToUri p) = p :=
  @Feijoa.LSP.uriToFilePath_filePathToUri

example :
    ∀ (src : String) (pos : Feijoa.LSP.LspPos) (tok : String),
      Feijoa.LSP.tokenAtPosition src pos = some tok →
      ∃ line toks s,
        (Feijoa.LSP.splitLines src)[pos.line]? = some line ∧
        Feijoa.Frontend.V2.lexV2Chars line.toList = .ok toks ∧
        s ∈ Feijoa.LSP.lineIdentSpans toks ∧
        s.text = tok ∧
        s.startCol ≤ pos.character ∧
        pos.character < s.endCol ∧
        (∀ col, s.startCol ≤ col → col < s.endCol →
          ∃ t ∈ toks,
            Feijoa.LSP.identTokWidth t.kind > 0 ∧
            t.span.col > 0 ∧
            t.span.col - 1 ≤ col ∧
            col < (t.span.col - 1) + Feijoa.LSP.identTokWidth t.kind) :=
  @Feijoa.LSP.tokenAtPosition_from_lex

example :
    ∀ (src : String) (m : Feijoa.Frontend.V2.V2Module),
      Feijoa.Frontend.V2.parseV2Chars src.toList = .ok m →
      Feijoa.LSP.extractModulePathQuick src = none ∨
      Feijoa.LSP.extractModulePathQuick src = some (Feijoa.CLI.modNameToPath m.name) :=
  @Feijoa.LSP.extractModulePathQuick_agrees_parseV2Chars

example :
    ∀ (src : String) (m : Feijoa.Frontend.V2.V2Module),
      Feijoa.Frontend.V2.parseV2Chars src.toList = .ok m →
      Feijoa.LSP.headerModulePath src = some (Feijoa.CLI.modNameToPath m.name) :=
  @Feijoa.LSP.headerModulePath_agrees_parseV2Chars

example :
    ∀ {sp : Feijoa.Frontend.Span} {toks : List Feijoa.Frontend.V2.V2Tok}
      {r : Feijoa.Frontend.Span × Nat},
      Feijoa.LSP.declSelFind sp toks = some r →
      ∃ pre t₀ post, toks = pre ++ t₀ :: post ∧ t₀.span = sp ∧
        ∃ t ∈ t₀ :: post, ∃ x, t.kind = .v1 (.ident x) ∧ t.span = r.1 ∧ x.length = r.2 :=
  @Feijoa.LSP.declSelFind_ident

#print axioms Feijoa.LSP.percentDecode_percentEncodePath
#print axioms Feijoa.LSP.uriToFilePath_filePathToUri
#print axioms Feijoa.LSP.tokenAtPosition_from_lex
#print axioms Feijoa.LSP.extractModulePathQuick_agrees_parseV2Chars
#print axioms Feijoa.LSP.declSelFind_ident
#print axioms Feijoa.LSP.headerModulePath_agrees_parseV2Chars

-- Issue #207: the stdio frame header reader is a pure scanner with a thin `IO` loop. The scanner
-- takes the line check as a parameter; production passes `headerLineValid`, which accepts ASCII
-- lines (`headerLineValid_ascii`).
example :
    ∀ (n : Nat), Feijoa.LSP.decimalValue (Feijoa.LSP.natDecimalBytes n) = some n :=
  Feijoa.LSP.decimalValue_natDecimalBytes

example :
    ∀ (valid : List UInt8 → Bool), (∀ l : List UInt8, (∀ b ∈ l, b < 128) → valid l = true) →
      ∀ (body : ByteArray),
      (Feijoa.LSP.natDecimalBytes body.size).length + 20 ≤ Feijoa.LSP.maxHeaderBytes →
      ∃ ls, Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init
          (Feijoa.LSP.lspFrameOf body).data.toList = .done ls ∧
        Feijoa.LSP.parseContentLength ls = .ok body.size :=
  Feijoa.LSP.scanHeader_lspFrameOf

example :
    ∀ (hs : List (List UInt8)), (∀ l ∈ hs, Feijoa.LSP.headerName l ≠ Feijoa.LSP.contentLengthName) →
      ∃ e, Feijoa.LSP.parseContentLength hs = .error e :=
  Feijoa.LSP.parseContentLength_missing

example :
    ∀ (valid : List UInt8 → Bool) (bs : List UInt8), Feijoa.LSP.maxHeaderBytes ≤ bs.length →
      (∀ ls, Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init bs ≠ .done ls) →
      ∃ e, Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init bs = .malformed e :=
  Feijoa.LSP.scanHeader_limit

example :
    ∀ (valid : List UInt8 → Bool) (bs : List UInt8), (∀ b ∈ bs, b ≠ 10) →
      Feijoa.LSP.maxHeaderBytes ≤ bs.length →
      Feijoa.LSP.scanHeader valid Feijoa.LSP.HeaderScan.init bs = .malformed .tooLong :=
  Feijoa.LSP.scanHeader_long_line

-- The server's header loop is `readHeaderFrom` over a standard-input byte source; over a list it
-- computes `scanHeader` and leaves `scanHeaderRest` unread (issue #207).
example :
    ∀ (valid : List UInt8 → Bool) (fuel : Nat) (s : Feijoa.LSP.HeaderScan) (bytes : List UInt8),
      Feijoa.LSP.maxHeaderBytes ≤ s.total + fuel →
      Id.run ((Feijoa.LSP.readHeaderFrom Feijoa.LSP.popByte valid fuel s).run bytes) =
        (Feijoa.LSP.scanHeader valid s bytes, Feijoa.LSP.scanHeaderRest valid s bytes) :=
  Feijoa.LSP.readHeaderFrom_scanHeader

#print axioms Feijoa.LSP.decimalValue_natDecimalBytes
#print axioms Feijoa.LSP.scanHeader_lspFrameOf
#print axioms Feijoa.LSP.parseContentLength_missing
#print axioms Feijoa.LSP.scanHeader_limit
#print axioms Feijoa.LSP.scanHeader_long_line
#print axioms Feijoa.LSP.readHeaderFrom_scanHeader

/-! ## V2 Cofibration Emission, α-Equivalence & Pigeonhole Fresh-Name Specifications (Issues #20, #21, #29) -/

example :
    ∀ (dNames : List Feijoa.Frontend.Name) (φ : Feijoa.Frontend.V2.ECof),
      dNames.Nodup →
      (∀ d ∈ dNames, d ≠ Feijoa.Frontend.wildcardName) →
      Feijoa.Frontend.V2.ecofBound dNames.length φ = true →
      Feijoa.Frontend.V2.scofToECof dNames (Feijoa.Frontend.V2.ecofToSCof dNames φ) = some φ :=
  @Feijoa.Frontend.V2.scofToECof_ecofToSCof

example :
    ∀ (dNames : List Feijoa.Frontend.Name) (φ φ' : Feijoa.Frontend.SCof)
      (e : Feijoa.Frontend.V2.ECof),
      Feijoa.Frontend.V2.scofToECof dNames φ = some e →
      Feijoa.Frontend.V2.scofToECof dNames φ' = some e →
      Feijoa.Frontend.V2.scofAlphaEq [] φ φ' = true :=
  @Feijoa.Frontend.V2.scofAlphaEq_complete

example :
    ∀ (mk : Nat → Feijoa.Frontend.Name) (_ : ∀ a b, mk a = mk b → a = b)
      (lctx : List Feijoa.Frontend.V2.LocalEntry)
      (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (extraAvoid : List Feijoa.Frontend.Name),
      let nm := Feijoa.Frontend.V2.pickFreshGenName mk lctx globals extraAvoid
      (∀ le ∈ lctx, le.name ≠ nm) ∧
      (∀ g ∈ globals, g.name ≠ nm) ∧
      nm ∉ extraAvoid :=
  @Feijoa.Frontend.V2.pickFreshGenName_fresh

example :
    ∀ (lctx : List Feijoa.Frontend.V2.LocalEntry)
      (globals : List Feijoa.Frontend.V2.GlobalInfo)
      (extraAvoid : List Feijoa.Frontend.Name),
      let nm := Feijoa.Frontend.V2.pickFreshWildName lctx globals extraAvoid
      (∀ le ∈ lctx, le.name ≠ nm) ∧
      (∀ g ∈ globals, g.name ≠ nm) ∧
      nm ∉ extraAvoid ∧
      nm ≠ Feijoa.Frontend.wildcardName :=
  @Feijoa.Frontend.V2.pickFreshWildName_fresh

#print axioms Feijoa.Frontend.V2.scofToECof_ecofToSCof
#print axioms Feijoa.Frontend.V2.scofAlphaEq_complete
#print axioms Feijoa.Frontend.V2.pickFreshGenName_fresh
#print axioms Feijoa.Frontend.V2.pickFreshWildName_fresh

/-! ## V2 Elaborator Budget Monotonicity Specifications (Issue #21) -/

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (st : Feijoa.Frontend.V2.ElabState) (l v : Feijoa.Frontend.V2.ELvl),
        Feijoa.Frontend.V2.zonkLvl f₁ st l = .ok v →
        Feijoa.Frontend.V2.zonkLvl f₂ st l = .ok v :=
  @Feijoa.Frontend.V2.zonkLvl_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (st : Feijoa.Frontend.V2.ElabState) (t v : Feijoa.Frontend.V2.ETm),
        Feijoa.Frontend.V2.zonk f₁ st t = .ok v →
        Feijoa.Frontend.V2.zonk f₂ st t = .ok v :=
  @Feijoa.Frontend.V2.zonk_mono

example :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (globals : List Feijoa.Frontend.V2.GlobalInfo)
        (curMod : Feijoa.Frontend.ModName)
        (impMods : List Feijoa.Frontend.ModName)
        (st : Feijoa.Frontend.V2.ElabState)
        (lctx : List Feijoa.Frontend.V2.LocalEntry)
        (t v : Feijoa.Frontend.V2.ETm),
        Feijoa.Frontend.V2.eWhnf f₁ globals curMod impMods st lctx t = .ok v →
        Feijoa.Frontend.V2.eWhnf f₂ globals curMod impMods st lctx t = .ok v :=
  @Feijoa.Frontend.V2.eWhnf_mono

#print axioms Feijoa.Frontend.V2.zonkLvl_mono
#print axioms Feijoa.Frontend.V2.zonk_mono
#print axioms Feijoa.Frontend.V2.eWhnf_mono

/-! ## Unified Import Resolution Specifications (Issue #30) -/

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath))
      (dir : Dir) (mp : Mod) (p : Path) (e : Feijoa.CLI.FileEntry RealPath),
      Feijoa.CLI.dirOffer candidates headerOf files dir mp = some (p, e) ↔
        ∃ pre suf, candidates dir mp = pre ++ p :: suf ∧
          files p = some e ∧
          (e.content?.bind headerOf = some mp ∨ e.content?.bind headerOf = none) ∧
          (∀ q ∈ pre, files q = none ∨
            ∃ e' hMod, files q = some e' ∧ e'.content?.bind headerOf = some hMod ∧ hMod ≠ mp) :=
  @Feijoa.CLI.dirOffer_spec

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (roots : List Dir) (fallbackDir? : Option Dir)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath)) (mp : Mod),
      (∃ o1 o2, Feijoa.CLI.resolveImport candidates headerOf roots fallbackDir? files mp = .ambiguous mp o1 o2) ↔
        ∃ r1 ∈ roots, ∃ r2 ∈ roots, ∃ p1 e1 p2 e2,
          Feijoa.CLI.dirOffer candidates headerOf files r1 mp = some (p1, e1) ∧
          Feijoa.CLI.dirOffer candidates headerOf files r2 mp = some (p2, e2) ∧
          e1.realPath ≠ e2.realPath :=
  @Feijoa.CLI.resolveImport_ambiguous_iff

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (roots₁ roots₂ : List Dir) (fallbackDir? : Option Dir)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath)) (mp : Mod),
      (∀ r, r ∈ roots₁ ↔ r ∈ roots₂) →
      (∀ p₁ p₂ e₁ e₂, files p₁ = some e₁ → files p₂ = some e₂ →
        e₁.realPath = e₂.realPath → e₁.content? = e₂.content?) →
      let res₁ := Feijoa.CLI.resolveImport candidates headerOf roots₁ fallbackDir? files mp
      let res₂ := Feijoa.CLI.resolveImport candidates headerOf roots₂ fallbackDir? files mp
      (∀ rp c,
        (∃ p e, res₁ = .offered p e ∧ e.realPath = rp ∧ e.content? = c) ↔
        (∃ p e, res₂ = .offered p e ∧ e.realPath = rp ∧ e.content? = c)) ∧
      ((∃ o1 o2, res₁ = .ambiguous mp o1 o2) ↔ (∃ o1 o2, res₂ = .ambiguous mp o1 o2)) ∧
      (res₁ = .missing ↔ res₂ = .missing) ∧
      ((∃ p e, res₁ = .nonOfferFallback p e) ↔ (∃ p e, res₂ = .nonOfferFallback p e)) :=
  @Feijoa.CLI.resolveImport_root_order_indep

example :
    ∀ {Dir Path RealPath Mod : Type} [DecidableEq RealPath] [DecidableEq Mod]
      (candidates : Dir → Mod → List Path)
      (headerOf : String → Option Mod)
      (roots : List Dir) (fb₁ fb₂ : Option Dir)
      (files : Path → Option (Feijoa.CLI.FileEntry RealPath)) (mp : Mod),
      (∃ r ∈ roots, (Feijoa.CLI.dirOffer candidates headerOf files r mp).isSome = true) →
      Feijoa.CLI.resolveImport candidates headerOf roots fb₁ files mp =
      Feijoa.CLI.resolveImport candidates headerOf roots fb₂ files mp :=
  @Feijoa.CLI.resolveImport_fallback_only_when_no_root_offers

#print axioms Feijoa.CLI.dirOffer_spec
#print axioms Feijoa.CLI.resolveImport_ambiguous_iff
#print axioms Feijoa.CLI.resolveImport_root_order_indep
#print axioms Feijoa.CLI.resolveImport_fallback_only_when_no_root_offers

/-! ## Extraction-vs-Kernel Weak-Head Simulation Specifications (Issue #15) -/

example :
    ∀ (fuel : Nat) {S : Feijoa.Syntax.Sig} {n : Nat} {Γ : Feijoa.Syntax.Ctx 0 n}
      {t v : Feijoa.Syntax.Tm 0 n},
      Feijoa.Bridge.NoKanSig S → Feijoa.Bridge.NoKanTm t →
      Feijoa.Kernel.whnfTm fuel true S [] Γ t = .ok v → Feijoa.Bridge.IsCanonTm v →
      Feijoa.Extract.extWhnfTm fuel S t = some v :=
  @Feijoa.Bridge.whnfTm_sim_extWhnfTm

example :
    ∀ (fuel : Nat) {S : Feijoa.Syntax.Sig} {n : Nat} {Γ : Feijoa.Syntax.Ctx 0 n}
      {A B : Feijoa.Syntax.Ty 0 n},
      Feijoa.Bridge.NoKanSig S → Feijoa.Bridge.NoKanTy A →
      Feijoa.Kernel.whnfTy fuel S [] Γ A = .ok B → Feijoa.Bridge.IsCanonTy B →
      Feijoa.Extract.extWhnfTy fuel S A = some B :=
  @Feijoa.Bridge.whnfTy_sim_extWhnfTy

example :
    ∀ {S : Feijoa.Syntax.Sig} {n : Nat} {Γ : Feijoa.Syntax.Ctx 0 n}
      {A B : Feijoa.Syntax.Ty 0 n} {fuel : Nat},
      Feijoa.Bridge.NoKanSig S → Feijoa.Bridge.NoKanTy A →
      Feijoa.Bridge.KernF2Norm S Γ A B fuel →
      Feijoa.Extract.extNormTy (fuel + 1) S A = some B ∧ B.isF2Skeleton = true :=
  @Feijoa.Bridge.kernF2Norm_extNormTy

example :
    ∀ (fuel : Nat) {S : Feijoa.Syntax.Sig} {n : Nat} {Γ : Feijoa.Syntax.Ctx 0 n}
      {A B : Feijoa.Syntax.Ty 0 n},
      Feijoa.Bridge.NoKanSig S → Feijoa.Bridge.NoKanTy A →
      Feijoa.Kernel.whnfTy fuel S [] Γ A = .ok B → B.isF2Skeleton = true →
      Feijoa.Extract.extNormTy (fuel + 2) S A = some B :=
  @Feijoa.Bridge.whnfTy_f2_extNormTy

#print axioms Feijoa.Bridge.whnfTm_sim_extWhnfTm
#print axioms Feijoa.Bridge.whnfTy_sim_extWhnfTy
#print axioms Feijoa.Bridge.kernF2Norm_extNormTy
#print axioms Feijoa.Bridge.whnfTy_f2_extNormTy

/-! ## Literal Evaluator & Conversion Hook Completeness (`M10.0n`, Issue #14) -/

example :
    ∀ {S : Feijoa.Syntax.Sig} {t : Feijoa.Syntax.Tm 0 0} {v d i : Nat},
      Feijoa.Kernel.LitEval S t v d i →
      ∀ {fuel budget : Nat}, d ≤ fuel → i ≤ budget →
        ∃ b', Feijoa.Kernel.litAll S [] .nil fuel budget t = .ok (some (v, b')) :=
  @Feijoa.Kernel.litAll_complete

example :
    ∀ {S : Feijoa.Syntax.Sig} {t : Feijoa.Syntax.Tm 0 0} {v d i : Nat},
      Feijoa.Kernel.LitEval S t v d i →
      ∀ {fuel : Nat}, d ≤ fuel → i ≤ Feijoa.Kernel.litBudget fuel →
        Feijoa.Kernel.evalNatLit fuel S [] .nil t = .ok (some v) :=
  @Feijoa.Kernel.evalNatLit_complete

example :
    ∀ {S : Feijoa.Syntax.Sig} {t u : Feijoa.Syntax.Tm 0 0} {a b dt it du iu : Nat},
      Feijoa.Kernel.LitEval S t a dt it →
      Feijoa.Kernel.LitEval S u b du iu →
      (Feijoa.Kernel.hasLitArg t = true ∨ Feijoa.Kernel.hasLitArg u = true) →
      ∀ {fuel : Nat}, dt ≤ fuel → du ≤ fuel →
        it ≤ Feijoa.Kernel.litBudget fuel → iu ≤ Feijoa.Kernel.litBudget fuel →
        ∀ (k : Unit → Feijoa.Kernel.CheckOutcome Bool),
          Feijoa.Kernel.convNatLit fuel S [] .nil t u k = .ok (decide (a = b)) :=
  @Feijoa.Kernel.convNatLit_complete

example :
    ∀ {S : Feijoa.Syntax.Sig} {ctm : Feijoa.Kernel.ConvTmFn} {cneut : Feijoa.Kernel.ConvNeutFn}
      {t u : Feijoa.Syntax.Tm 0 0} {a b dt it du iu : Nat},
      Feijoa.Kernel.LitEval S t a dt it →
      Feijoa.Kernel.LitEval S u b du iu →
      (Feijoa.Kernel.hasLitArg t = true ∨ Feijoa.Kernel.hasLitArg u = true) →
      ∀ {fuel : Nat}, dt ≤ fuel → du ≤ fuel →
        it ≤ Feijoa.Kernel.litBudget fuel → iu ≤ Feijoa.Kernel.litBudget fuel →
        Feijoa.Kernel.convTmDirectCore fuel S ctm cneut [] .nil t u .nat = .ok (decide (a = b)) :=
  @Feijoa.Kernel.convTmDirectCore_nat_lit_complete

#print axioms Feijoa.Kernel.litAll_complete
#print axioms Feijoa.Kernel.evalNatLit_complete
#print axioms Feijoa.Kernel.convNatLit_complete
#print axioms Feijoa.Kernel.convTmDirectCore_nat_lit_complete

/-! ## `V2` Named Structures Specification (`M10.3`) -/

example :
    ∀ (avoid : List Feijoa.Frontend.Name),
      Feijoa.Frontend.V2.pickFreshSelfName avoid ∉ avoid :=
  @Feijoa.Frontend.V2.pickFreshSelfName_fresh

example :
    ∀ (sd : Feijoa.Frontend.V2.V2StructDecl),
      (Feijoa.Frontend.V2.expandStructDecl sd).map (·.name) =
        sd.name :: Feijoa.Frontend.V2.structMkName sd.name ::
          (sd.parents.map (fun p => Feijoa.Frontend.V2.structProjName sd.name p.fieldName) ++
           sd.fields.map (fun f => Feijoa.Frontend.V2.structProjName sd.name f.name)) :=
  @Feijoa.Frontend.V2.expandStructDecl_names

example :
    ∀ (sd : Feijoa.Frontend.V2.V2StructDecl),
      ∃ d rest, Feijoa.Frontend.V2.expandStructDecl sd = d :: rest ∧
        d.kind = .defDecl ∧
        d.name = sd.name ∧
        d.levelParams = sd.levelParams ∧
        d.params = sd.params ∧
        d.retTy = sd.retTy ∧
        d.structMeta? = some
          { paramCount := sd.params.length
            parents := sd.parents.map (fun p => ⟨p.fieldName, p.parentMod?, p.parentName⟩)
            ownFields := sd.fields.map (·.name) } :=
  @Feijoa.Frontend.V2.expandStructDecl_head

example :
    ∀ (sd : Feijoa.Frontend.V2.V2StructDecl),
      ∀ d ∈ (Feijoa.Frontend.V2.expandStructDecl sd).drop 2,
        d.params.map (·.mode) =
          sd.params.map (fun _ => Feijoa.Frontend.V2.BinderMode.implicit) ++ [.explicit] :=
  @Feijoa.Frontend.V2.expandStructDecl_proj_modes

#print axioms Feijoa.Frontend.V2.pickFreshSelfName_fresh
#print axioms Feijoa.Frontend.V2.expandStructDecl_names
#print axioms Feijoa.Frontend.V2.expandStructDecl_head
#print axioms Feijoa.Frontend.V2.expandStructDecl_proj_modes

/-! ## `V2` Sections Specification (`M10.3s`) -/

example :
    ∀ (vars : List Feijoa.Frontend.V2.V2Param) (isDirect : Feijoa.Frontend.Name → Bool),
      (Feijoa.Frontend.V2.selectSectionVars vars isDirect).Sublist vars :=
  @Feijoa.Frontend.V2.selectSectionVars_sublist

example :
    ∀ {vars : List Feijoa.Frontend.V2.V2Param} {isDirect : Feijoa.Frontend.Name → Bool}
      {p : Feijoa.Frontend.V2.V2Param},
      p ∈ vars → isDirect p.name = true →
      p ∈ Feijoa.Frontend.V2.selectSectionVars vars isDirect :=
  @Feijoa.Frontend.V2.selectSectionVars_direct_mem

example :
    ∀ {vars xs ys zs : List Feijoa.Frontend.V2.V2Param} {isDirect : Feijoa.Frontend.Name → Bool}
      {p q : Feijoa.Frontend.V2.V2Param},
      vars = xs ++ p :: ys ++ q :: zs →
      vars.Nodup →
      q ∈ Feijoa.Frontend.V2.selectSectionVars vars isDirect →
      Feijoa.Frontend.V2.v2VarFree p.name q.ty = true →
      p ∈ Feijoa.Frontend.V2.selectSectionVars vars isDirect :=
  @Feijoa.Frontend.V2.selectSectionVars_dep_mem

example :
    ∀ {ctx : Feijoa.Frontend.V2.SectionCtx} {d d' : Feijoa.Frontend.V2.V2Decl},
      Feijoa.Frontend.V2.expandSectionDecl ctx d = .ok d' →
      let selVars := Feijoa.Frontend.V2.selectSectionVars ctx.vars (Feijoa.Frontend.V2.declDirectVar ctx d)
      let selUnivs := Feijoa.Frontend.V2.selectSectionUnivs ctx.univs (Feijoa.Frontend.V2.declDirectUniv ctx selVars d)
      d'.kind = d.kind ∧
      d'.name = d.name ∧
      d'.levelParams = selUnivs ++ d.levelParams ∧
      d'.params = selVars ++ d.params ∧
      d'.retTy = d.retTy ∧
      d'.body = d.body ∧
      d'.structMeta? = d.structMeta? :=
  @Feijoa.Frontend.V2.expandSectionDecl_spec

example :
    ∀ (ctx : Feijoa.Frontend.V2.SectionCtx) (d : Feijoa.Frontend.V2.V2Decl)
      (b1 b2 : Option Feijoa.Frontend.V2.V2Expr) {d1 : Feijoa.Frontend.V2.V2Decl},
      Feijoa.Frontend.V2.expandSectionDecl ctx { d with body := b1 } = .ok d1 →
      ∃ d2, Feijoa.Frontend.V2.expandSectionDecl ctx { d with body := b2 } = .ok d2 ∧
        d2.kind = d1.kind ∧
        d2.name = d1.name ∧
        d2.levelParams = d1.levelParams ∧
        d2.params = d1.params ∧
        d2.retTy = d1.retTy ∧
        d2.body = b2 :=
  @Feijoa.Frontend.V2.expandSectionDecl_body_irrelevant

#print axioms Feijoa.Frontend.V2.selectSectionVars_sublist
#print axioms Feijoa.Frontend.V2.selectSectionVars_direct_mem
#print axioms Feijoa.Frontend.V2.selectSectionVars_dep_mem
#print axioms Feijoa.Frontend.V2.expandSectionDecl_spec
#print axioms Feijoa.Frontend.V2.expandSectionDecl_body_irrelevant

/-! ## `V2` Selective, Hiding, Qualified & Aliased Import Controls (`Phase 11.4`) -/

example :
    ∀ {α : Type} {entryMod : α → Feijoa.Frontend.ModName}
      {entryName : α → Feijoa.Frontend.Name} {entries : List α}
      {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.V2.V2ImportSpec} {x : Feijoa.Frontend.Name} {e : α},
      e ∈ entries → entryMod e = curMod → entryName e = x →
      ∃ e', Feijoa.Frontend.V2.resolveVisibleUnqual entryMod entryName entries curMod specs x = .localHit e' :=
  @Feijoa.Frontend.V2.resolveVisibleUnqual_curMod_wins

example :
    ∀ {α : Type} {entryMod : α → Feijoa.Frontend.ModName}
      {entryName : α → Feijoa.Frontend.Name} {entries : List α}
      {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.V2.V2ImportSpec} {x : Feijoa.Frontend.Name} {e : α},
      Feijoa.Frontend.V2.resolveVisibleUnqual entryMod entryName entries curMod specs x = .importedHit e →
      entryName e = x ∧
      Feijoa.Frontend.V2.allowsImportName specs (entryMod e) x = true ∧
      (∀ e' ∈ entries, entryName e' = x → entryMod e' ≠ curMod) ∧
      (∀ e' ∈ entries, entryName e' = x →
        Feijoa.Frontend.V2.allowsImportName specs (entryMod e') x = true →
        entryMod e' = entryMod e) :=
  @Feijoa.Frontend.V2.resolveVisibleUnqual_importedHit_sound

example :
    ∀ {α : Type} {entryMod : α → Feijoa.Frontend.ModName}
      {entryName : α → Feijoa.Frontend.Name} {entries : List α}
      {curMod m : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.V2.V2ImportSpec} {x : Feijoa.Frontend.Name} {e : α},
      Feijoa.Frontend.V2.allowsImportName specs m x = false →
      Feijoa.Frontend.V2.resolveVisibleUnqual entryMod entryName entries curMod specs x = .importedHit e →
      entryMod e ≠ m :=
  @Feijoa.Frontend.V2.resolveVisibleUnqual_blocked_never_importedHit

example :
    ∀ {env : Feijoa.Frontend.V2.V2MetaEnv} {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.V2.V2ImportSpec} {x : Feijoa.Frontend.Name}
      {e : Feijoa.Frontend.V2.V2MetaEntry},
      e ∈ env → e.mod = curMod → e.name = x →
      ∃ e', Feijoa.Frontend.V2.resolveMetaUnqual env curMod specs x = .inCurMod e' :=
  @Feijoa.Frontend.V2.resolveMetaUnqual_curMod_wins

example :
    ∀ {env : Feijoa.Frontend.V2.V2MetaEnv} {curMod : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.V2.V2ImportSpec} {x : Feijoa.Frontend.Name}
      {e : Feijoa.Frontend.V2.V2MetaEntry},
      Feijoa.Frontend.V2.resolveMetaUnqual env curMod specs x = .uniqueImport e →
      e.name = x ∧
      Feijoa.Frontend.V2.allowsImportName specs e.mod x = true ∧
      (∀ e' ∈ env, e'.name = x → e'.mod ≠ curMod) ∧
      (∀ e' ∈ env, e'.name = x →
        Feijoa.Frontend.V2.allowsImportName specs e'.mod x = true → e'.mod = e.mod) :=
  @Feijoa.Frontend.V2.resolveMetaUnqual_uniqueImport_sound

example :
    ∀ {env : Feijoa.Frontend.V2.V2MetaEnv} {curMod m : Feijoa.Frontend.ModName}
      {specs : List Feijoa.Frontend.V2.V2ImportSpec} {x : Feijoa.Frontend.Name}
      {e : Feijoa.Frontend.V2.V2MetaEntry},
      Feijoa.Frontend.V2.allowsImportName specs m x = false →
      Feijoa.Frontend.V2.resolveMetaUnqual env curMod specs x = .uniqueImport e →
      e.mod ≠ m :=
  @Feijoa.Frontend.V2.resolveMetaUnqual_blocked_never_unique

example :
    ∀ {specs : List Feijoa.Frontend.V2.V2ImportSpec} {m : Feijoa.Frontend.ModName}
      {x : Feijoa.Frontend.Name},
      (∀ s ∈ specs, s.filter = .qualified) →
      Feijoa.Frontend.V2.allowsImportName specs m x = false :=
  @Feijoa.Frontend.V2.allowsImportName_all_qualified

example :
    ∀ {curMod : Feijoa.Frontend.ModName} {specs : List Feijoa.Frontend.V2.V2ImportSpec}
      {aliases : List (Feijoa.Frontend.ModName × Feijoa.Frontend.ModName)},
      Feijoa.Frontend.V2.buildModAliasesChecked curMod specs = .ok aliases →
      ∀ p ∈ aliases, ∀ q ∈ aliases, p.1 = q.1 → p.2 = q.2 :=
  @Feijoa.Frontend.V2.buildModAliasesChecked_consistent

#print axioms Feijoa.Frontend.V2.resolveVisibleUnqual_curMod_wins
#print axioms Feijoa.Frontend.V2.resolveVisibleUnqual_importedHit_sound
#print axioms Feijoa.Frontend.V2.resolveVisibleUnqual_blocked_never_importedHit
#print axioms Feijoa.Frontend.V2.resolveMetaUnqual_curMod_wins
#print axioms Feijoa.Frontend.V2.resolveMetaUnqual_uniqueImport_sound
#print axioms Feijoa.Frontend.V2.resolveMetaUnqual_blocked_never_unique
#print axioms Feijoa.Frontend.V2.allowsImportName_all_qualified
#print axioms Feijoa.Frontend.V2.buildModAliasesChecked_consistent

/-! ## RFC 8259 JSON Round-Trip & `.fjc` Cache / Trust-Boundary Specifications (Issue #139) -/

example :
    ∀ (v : Feijoa.CLI.JsonVal) (maxItems : Nat),
      v.wf = true → v.minFuel ≤ maxItems →
      Feijoa.CLI.parseJson v.render maxItems = .ok v :=
  @Feijoa.CLI.parseJson_render

example :
    ∀ (a : Feijoa.CLI.CacheArtifact),
      Feijoa.CLI.CacheArtifact.fromJson? a.toJson = some a :=
  @Feijoa.CLI.CacheArtifact.fromJson?_toJson

example :
    ∀ (a : Feijoa.CLI.CacheArtifact),
      Feijoa.CLI.CacheArtifact.parse? a.render = some a :=
  @Feijoa.CLI.CacheArtifact.parse?_render

example :
    ∀ (mode : String) (fuel : Nat) (checkerId : String)
      (files : Feijoa.CLI.ModulePath → Option String)
      (report : Feijoa.Frontend.V2.CheckV2Report)
      {art : Feijoa.CLI.CacheArtifact},
      art ∈ Feijoa.CLI.buildCacheArtifacts mode fuel checkerId files report →
      ∃ k ∈ Feijoa.CLI.computeGraphKeys mode fuel checkerId files report.v2Modules,
        k.modPath = art.moduleName ∧
        Feijoa.CLI.artifactMismatch mode fuel checkerId k art = none :=
  @Feijoa.CLI.artifactMismatch_buildCacheArtifacts

example :
    ∀ {checkerId : String} {res : Feijoa.CLI.CacheResolution}
      {mp : Feijoa.CLI.ModulePath},
      mp ∈ Feijoa.CLI.trustedModulePaths checkerId res →
      Feijoa.CLI.isCacheKey checkerId = true ∧
      mp ∈ res.hitMods ∧
      ∃ k ∈ res.keys, k.modPath = mp ∧
        ∀ imp ∈ k.importKeys, imp.1 ∈ Feijoa.CLI.trustedModulePaths checkerId res :=
  @Feijoa.CLI.trustedModulePaths_spec

#print axioms Feijoa.CLI.parseJson_render
#print axioms Feijoa.CLI.CacheArtifact.fromJson?_toJson
#print axioms Feijoa.CLI.CacheArtifact.parse?_render
#print axioms Feijoa.CLI.artifactMismatch_buildCacheArtifacts
#print axioms Feijoa.CLI.trustedModulePaths_spec

/-! ## Stage 1 Complete 0-Dimensional Cofibration Satisfaction & Refutation (Issue #147) -/

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Extract.extCofEval0 φ = true →
      Feijoa.Rules.CofEntails (d := 0) [] φ :=
  @Feijoa.Extract.extCofEval0_sound

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Rules.CofEntails (d := 0) [] φ →
      Feijoa.Extract.extCofEval0 φ = true :=
  @Feijoa.Extract.extCofEval0_complete

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Extract.isRefutable0 φ = true →
      Feijoa.Rules.CofEntails (d := 0) [φ] .cbot :=
  @Feijoa.Extract.isRefutable0_sound

example :
    ∀ {φ : Feijoa.Syntax.Cof 0},
      Feijoa.Rules.CofEntails (d := 0) [φ] .cbot →
      Feijoa.Extract.isRefutable0 φ = true :=
  @Feijoa.Extract.isRefutable0_complete

#print axioms Feijoa.Extract.extCofEval0_sound
#print axioms Feijoa.Extract.extCofEval0_complete
#print axioms Feijoa.Extract.isRefutable0_sound
#print axioms Feijoa.Extract.isRefutable0_complete

/-! ## Stage 3 Typed `EnvNames` Binder-Freshness & Linear Accumulator Equivalence (Issue #151) -/

example :
    ∀ {depth d' : Nat} {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      {names : Feijoa.Extract.EnvNames Γ},
      Feijoa.Extract.EnvNames.FreshBelow depth names →
      depth ≤ d' →
      ∀ (m : Feijoa.Extract.IRMem Γ A),
        Feijoa.Extract.lookupVarName names m ≠ Feijoa.Extract.freshVarName d' :=
  @Feijoa.Extract.lookupVarName_ne_fresh_ge

example :
    ∀ {depth : Nat} {Γ : List Feijoa.Extract.IRTy} {A₁ A₂ : Feijoa.Extract.IRTy}
      {names : Feijoa.Extract.EnvNames Γ},
      Feijoa.Extract.EnvNames.FreshBelow depth names →
      ∀ {m₁ : Feijoa.Extract.IRMem Γ A₁} {m₂ : Feijoa.Extract.IRMem Γ A₂},
        Feijoa.Extract.lookupVarName names m₁ = Feijoa.Extract.lookupVarName names m₂ →
        m₁.idx = m₂.idx :=
  @Feijoa.Extract.lookupVarName_idx_injective

example :
    ∀ {depth : Nat} {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      {names : Feijoa.Extract.EnvNames Γ},
      Feijoa.Extract.EnvNames.FreshBelow depth names →
      ∀ (e : Feijoa.Extract.IRExpr Γ A),
        Feijoa.Extract.AllSubenvsFresh depth names e :=
  @Feijoa.Extract.emitIRExpr_allSubenvsFresh

example :
    ∀ {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      (e : Feijoa.Extract.IRExpr Γ A),
      Feijoa.Extract.emitIRExprAST e = Feijoa.Extract.emitIRExprASTSpec e :=
  @Feijoa.Extract.emitIRExprAST_eq_spec

example :
    ∀ (depth : Nat) {Γ : List Feijoa.Extract.IRTy} {A : Feijoa.Extract.IRTy}
      (names : Feijoa.Extract.EnvNames Γ) (e : Feijoa.Extract.IRExpr Γ A),
      Feijoa.Extract.emitIRExpr depth names e =
        Feijoa.Extract.emitIRExprSpec depth names e :=
  @Feijoa.Extract.emitIRExpr_eq_spec

#print axioms Feijoa.Extract.lookupVarName_ne_fresh_ge
#print axioms Feijoa.Extract.lookupVarName_idx_injective
#print axioms Feijoa.Extract.emitIRExpr_allSubenvsFresh
#print axioms Feijoa.Extract.emitIRExprAST_eq_spec
#print axioms Feijoa.Extract.emitIRExpr_eq_spec

/-! ## Incremental LSP Prefix-Checking & Accepting-Snapshot Soundness (Issue #138) -/

example :
    ∀ {d1 d2 : Feijoa.Frontend.V2.V2Decl},
      Feijoa.Frontend.V2.V2Decl.beqNoSpan d1 d2 = true →
      d1.eraseSpan = d2.eraseSpan :=
  @Feijoa.LSP.V2Decl.beqNoSpan_eq

example :
    ∀ {ss1 ss2 : List Feijoa.Frontend.V2.V2ImportSpec},
      Feijoa.Frontend.V2.V2ImportSpecs.beqNoSpan ss1 ss2 = true →
      ss1.map Feijoa.Frontend.V2.V2ImportSpec.eraseSpan =
        ss2.map Feijoa.Frontend.V2.V2ImportSpec.eraseSpan :=
  @Feijoa.LSP.V2ImportSpecs.beqNoSpan_eq

example :
    ∀ {fuel : Nat} {env : Feijoa.Frontend.V2.V2MetaEnv}
      {curMod : Feijoa.Frontend.ModName}
      {ss1 ss2 : List Feijoa.Frontend.V2.V2ImportSpec}
      {d1 d2 : Feijoa.Frontend.V2.V2Decl} {sd : Feijoa.Frontend.SDecl},
      ss1.map Feijoa.Frontend.V2.V2ImportSpec.eraseSpan =
        ss2.map Feijoa.Frontend.V2.V2ImportSpec.eraseSpan →
      d1.eraseSpan = d2.eraseSpan →
      Feijoa.Frontend.V2.checkV2DeclMatches fuel env curMod ss1 d1 sd = .ok () →
      Feijoa.Frontend.V2.checkV2DeclMatches fuel env curMod ss2 d2 sd = .ok () :=
  @Feijoa.LSP.checkV2DeclMatches_congr

example :
    ∀ {fuel : Nat} {deps : List Feijoa.Frontend.V2.V2Module}
      {v1Deps : List Feijoa.Frontend.SModule} {metaEnv : Feijoa.Frontend.V2.V2MetaEnv}
      {globals : List Feijoa.Frontend.V2.GlobalInfo} {st : Feijoa.Frontend.CheckState},
      Feijoa.LSP.checkDepsPrefix fuel deps = .ok (v1Deps, metaEnv, globals, st) →
      Feijoa.Frontend.V2.checkV2ModsMatches (fuel + 512) [] deps v1Deps = .ok metaEnv ∧
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState v1Deps = .ok st ∧
      Feijoa.Frontend.V2.V2ModsMatch [] deps v1Deps metaEnv ∧
      Feijoa.Frontend.checkSModules v1Deps fuel = .ok (Feijoa.Frontend.reportOfCheckState v1Deps st) ∧
      Feijoa.Rules.SigWf st.sig :=
  @Feijoa.LSP.checkDepsPrefix_sound

example :
    ∀ {fuel : Nat} {v2Deps : List Feijoa.Frontend.V2.V2Module}
      {v1Deps : List Feijoa.Frontend.SModule}
      {metaEnvDeps metaEnvStart metaEnvEnd : Feijoa.Frontend.V2.V2MetaEnv}
      {stDeps stStart stEnd : Feijoa.Frontend.CheckState}
      {rootMod : Feijoa.Frontend.V2.V2Module} {curMod : Feijoa.Frontend.ModName}
      {impSpecs : List Feijoa.Frontend.V2.V2ImportSpec}
      {prefV2Decls tailV2Decls : List Feijoa.Frontend.V2.V2Decl}
      {prefSDecls : List Feijoa.Frontend.SDecl}
      {globalsStart globalsEnd : List Feijoa.Frontend.V2.GlobalInfo}
      {newCks : List Feijoa.LSP.DeclCheckpoint},
      Feijoa.Frontend.V2.checkV2ModsMatches (fuel + 512) [] v2Deps v1Deps = .ok metaEnvDeps →
      Feijoa.Frontend.checkModList fuel Feijoa.Frontend.initCheckState v1Deps = .ok stDeps →
      rootMod.name = curMod →
      rootMod.effectiveImportSpecs = impSpecs →
      impSpecs.map (·.mod) = rootMod.imports.map Prod.snd →
      rootMod.decls = prefV2Decls ++ tailV2Decls →
      Feijoa.Frontend.V2.checkV2DeclsMatches (fuel + 512) curMod impSpecs metaEnvDeps prefV2Decls prefSDecls =
        .ok metaEnvStart →
      Feijoa.Frontend.checkModDecls fuel curMod (impSpecs.map (·.mod)) stDeps prefSDecls = .ok stStart →
      Feijoa.LSP.checkDeclsIncremental fuel curMod impSpecs globalsStart metaEnvStart stStart tailV2Decls [] =
        .allOk newCks globalsEnd metaEnvEnd stEnd →
      let curSMod : Feijoa.Frontend.SModule :=
        { name := rootMod.name, imports := rootMod.imports, decls := prefSDecls ++ newCks.map (·.sDecl) }
      let fullRep := Feijoa.Frontend.reportOfCheckState (v1Deps ++ [curSMod]) stEnd
      Feijoa.Frontend.V2.checkV2ValidatedModules fuel (v2Deps ++ [rootMod]) (v1Deps ++ [curSMod]) =
        .ok (metaEnvEnd, fullRep) ∧
      Feijoa.Frontend.V2.V2ModsMatch [] (v2Deps ++ [rootMod]) fullRep.modules metaEnvEnd ∧
      (fullRep.decls.map (fun cd => (cd.mod, cd.source)) = Feijoa.Frontend.allSourceDecls fullRep.modules ∧
       fullRep.sig.len = fullRep.decls.length) ∧
      (∀ cd ∈ fullRep.decls,
        fullRep.sig.lookup cd.declId = some cd.core ∧
        Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
        (∃ m ∈ fullRep.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
      Feijoa.Rules.SigWf fullRep.sig ∧
      (Feijoa.Frontend.AssumptionsSound fullRep.sig fullRep.ledger ∧
       ∀ cd ∈ fullRep.decls, cd.assumptions = Feijoa.Frontend.lookupAssumptions fullRep.ledger cd.declId) :=
  @Feijoa.LSP.checkDeclsIncremental_allOk_sound

example :
    ∀ {st : Feijoa.LSP.ServerState} {uri : String} {version? : Option Nat}
      {text : String} {diag : Feijoa.CLI.Diagnostic} {disk : Feijoa.LSP.WorkspaceDiskMap},
      Feijoa.LSP.ServerStateInv st →
      let out := Feijoa.LSP.recordPreCheckDiagnostic st uri version? text diag disk
      Feijoa.LSP.ServerStateInv out.1 ∧
      (Feijoa.LSP.findSnapshot out.1 uri).map (·.checkedOk) = some false :=
  @Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv

example :
    ∀ {disk : Feijoa.LSP.WorkspaceDiskMap} {st : Feijoa.LSP.ServerState}
      {uri : String} {version? : Option Nat} {text : String},
      Feijoa.LSP.ServerStateInv st →
      let (st', _) := Feijoa.LSP.analyzeDocument disk st uri version? text
      Feijoa.LSP.ServerStateInv st' ∧
      ((Feijoa.LSP.findSnapshot st' uri).map (·.checkedOk) = some true →
        ∃ (rootMod : Feijoa.Frontend.V2.V2Module)
          (v2Mods : List Feijoa.Frontend.V2.V2Module)
          (v1Mods : List Feijoa.Frontend.SModule)
          (metaEnv : Feijoa.Frontend.V2.V2MetaEnv)
          (report : Feijoa.Frontend.CheckCharReport),
          let files := Feijoa.CLI.filesToCharMap (Feijoa.LSP.effectiveFilesFor disk st uri version? text rootMod.name)
          Feijoa.Frontend.V2.ParsesV2CharSource text.toList rootMod ∧
          rootMod ∈ v2Mods ∧
          Feijoa.Frontend.V2.V2ModuleGraphValid files rootMod.name v2Mods ∧
          (∀ m ∈ v2Mods, ∃ cs, files m.name = some cs ∧ Feijoa.Frontend.V2.ParsesV2CharSource cs m) ∧
          Feijoa.Frontend.V2.checkV2ValidatedModules st.fuel v2Mods v1Mods = .ok (metaEnv, report) ∧
          Feijoa.Frontend.V2.V2ModsMatch [] v2Mods report.modules metaEnv ∧
          (report.decls.map (fun cd => (cd.mod, cd.source)) = Feijoa.Frontend.allSourceDecls report.modules ∧
           report.sig.len = report.decls.length) ∧
          (∀ cd ∈ report.decls,
            report.sig.lookup cd.declId = some cd.core ∧
            Feijoa.Frontend.ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
            (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
          Feijoa.Rules.SigWf report.sig ∧
          (Feijoa.Frontend.AssumptionsSound report.sig report.ledger ∧
           ∀ cd ∈ report.decls, cd.assumptions = Feijoa.Frontend.lookupAssumptions report.ledger cd.declId)) :=
  @Feijoa.LSP.analyzeDocument_checkedOk_sound

example :
    ∀ {disk : Feijoa.LSP.WorkspaceDiskMap} {st : Feijoa.LSP.ServerState}
      {msg : Feijoa.CLI.JsonVal},
      Feijoa.LSP.ServerStateInv st →
      let (st', _) := Feijoa.LSP.handleMessage disk st msg
      Feijoa.LSP.ServerStateInv st' ∧
      (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → Feijoa.LSP.AcceptedSnapshotSound snap) :=
  @Feijoa.LSP.handleMessage_checkedOk_sound

example :
    ∀ {disk : Feijoa.LSP.WorkspaceDiskMap} {st : Feijoa.LSP.ServerState}
      {rawBody : String},
      Feijoa.LSP.ServerStateInv st →
      let (st', _) := Feijoa.LSP.handleRawMessage disk st rawBody
      Feijoa.LSP.ServerStateInv st' ∧
      (∀ snap ∈ st'.docSnapshots, snap.checkedOk = true → Feijoa.LSP.AcceptedSnapshotSound snap) :=
  @Feijoa.LSP.handleRawMessage_checkedOk_sound

example :
    ∀ {fuel : Nat} {curMod : Feijoa.Frontend.ModName} {impSpecs : List Feijoa.Frontend.V2.V2ImportSpec}
      {ds : List Feijoa.Frontend.V2.V2Decl} {globals globalsEnd : List Feijoa.Frontend.V2.GlobalInfo}
      {metaEnv metaEnvEnd : Feijoa.Frontend.V2.V2MetaEnv}
      {st stEnd : Feijoa.Frontend.CheckState} {sds : List Feijoa.Frontend.SDecl}
      (revCks : List Feijoa.LSP.DeclCheckpoint),
      Feijoa.Frontend.V2.elabV2Decls fuel curMod impSpecs globals ds = .ok (sds, globalsEnd) →
      Feijoa.Frontend.V2.checkV2DeclsMatches (fuel + 512) curMod impSpecs metaEnv ds sds = .ok metaEnvEnd →
      Feijoa.Frontend.checkModDecls fuel curMod (impSpecs.map (·.mod)) st sds = .ok stEnd →
      ∃ cks, Feijoa.LSP.checkDeclsIncremental fuel curMod impSpecs globals metaEnv st ds revCks =
        .allOk cks globalsEnd metaEnvEnd stEnd :=
  @Feijoa.LSP.checkDeclsIncremental_complete

example :
    ∀ {files : Feijoa.Frontend.ModName → Option (List Char)} {root : Feijoa.Frontend.ModName}
      {fuel : Nat} {r : Feijoa.Frontend.V2.CheckV2Report},
      Feijoa.Frontend.V2.checkV2CharModules files root fuel = .ok r →
      ∃ (deps : List Feijoa.Frontend.V2.V2Module) (rootMod : Feijoa.Frontend.V2.V2Module)
        (v1Deps : List Feijoa.Frontend.SModule) (metaEnvDeps : Feijoa.Frontend.V2.V2MetaEnv)
        (globalsDeps : List Feijoa.Frontend.V2.GlobalInfo) (stDeps : Feijoa.Frontend.CheckState),
        Feijoa.Frontend.V2.loadV2ModuleGraph (fuel + 64) files root = .ok (deps ++ [rootMod]) ∧
        rootMod.name = root ∧
        Feijoa.LSP.checkDepsPrefix fuel deps = .ok (v1Deps, metaEnvDeps, globalsDeps, stDeps) ∧
        Feijoa.Frontend.V2.checkImportSpecNames rootMod.name globalsDeps rootMod.effectiveImportSpecs = .ok () ∧
        ∃ cks globalsEnd metaEnvEnd stEnd,
          Feijoa.LSP.checkDeclsIncremental fuel rootMod.name rootMod.effectiveImportSpecs
            globalsDeps metaEnvDeps stDeps rootMod.decls [] = .allOk cks globalsEnd metaEnvEnd stEnd :=
  @Feijoa.LSP.checkV2CharModules_coldPath

#print axioms Feijoa.LSP.V2Decl.beqNoSpan_eq
#print axioms Feijoa.LSP.V2ImportSpecs.beqNoSpan_eq
#print axioms Feijoa.LSP.checkV2DeclMatches_congr
#print axioms Feijoa.LSP.checkDepsPrefix_sound
#print axioms Feijoa.LSP.checkDeclsIncremental_allOk_sound
#print axioms Feijoa.LSP.recordPreCheckDiagnostic_preserves_inv
#print axioms Feijoa.LSP.analyzeDocument_checkedOk_sound
#print axioms Feijoa.LSP.handleMessage_checkedOk_sound
#print axioms Feijoa.LSP.handleRawMessage_checkedOk_sound
#print axioms Feijoa.LSP.checkDeclsIncremental_complete
#print axioms Feijoa.LSP.checkV2CharModules_coldPath

/-! ## Issue #150: `PrettyV1` `parseChars` Round-Trip & `ElabIR` Binder-Hygiene / Hint-Reconstruction Specs -/

example :
    ∀ {m : Feijoa.Frontend.SModule},
      Feijoa.Frontend.V2.PrettyWf m = true →
      ∃ toks : List Feijoa.Frontend.Tok,
        Feijoa.Frontend.lexChars (Feijoa.Frontend.V2.prettySModuleChars m) = .ok toks ∧
        toks.map (·.kind) = (Feijoa.Frontend.V2.prettySModuleItems m).filterMap Feijoa.Frontend.V2.V1EmitItem.tok? :=
  @Feijoa.Frontend.V2.lexChars_prettySModuleChars

example :
    ∀ {m : Feijoa.Frontend.SModule},
      Feijoa.Frontend.V2.PrettyWf m = true →
      ∃ m' : Feijoa.Frontend.SModule,
        Feijoa.Frontend.parseChars (Feijoa.Frontend.V2.prettySModuleChars m) = .ok m' ∧
        Feijoa.Frontend.V2.eraseModSpans m' = Feijoa.Frontend.V2.eraseModSpans m :=
  @Feijoa.Frontend.V2.parseChars_prettySModuleChars

example :
    ∀ {m : Feijoa.Frontend.SModule} {cs : List Char},
      Feijoa.Frontend.V2.prettySModuleCheckedChars m = .ok cs →
      cs = Feijoa.Frontend.V2.prettySModuleChars m ∧
        ∃ m', Feijoa.Frontend.parseChars cs = .ok m' ∧
          Feijoa.Frontend.V2.eraseModSpans m' = Feijoa.Frontend.V2.eraseModSpans m :=
  @Feijoa.Frontend.V2.prettySModuleCheckedChars_roundTrip

example :
    ∀ (ctx : List Feijoa.Frontend.Name) (nm : Feijoa.Frontend.Name),
      (Feijoa.Frontend.lookupLocal ctx nm).map Fin.val = Feijoa.Frontend.V2.lookupNameIdx nm ctx :=
  @Feijoa.Frontend.V2.lookupLocal_val_eq_lookupNameIdx

example :
    ∀ {fuel : Nat} {mod : Feijoa.Frontend.ModName} {decl : Feijoa.Frontend.Name}
      {sp : Feijoa.Frontend.Span} {st : Feijoa.Frontend.V2.ElabState}
      (t : Feijoa.Frontend.V2.ETm) {dNames tNames : List Feijoa.Frontend.Name}
      {s : Feijoa.Frontend.SExpr},
      Feijoa.Frontend.V2.etmToSExpr fuel mod decl sp st dNames tNames t = .ok s →
      Feijoa.Frontend.V2.sexprToETm dNames tNames s = some (t.emitNorm fuel st) :=
  @Feijoa.Frontend.V2.sexprToETm_etmToSExpr

example :
    ∀ {fuel : Nat} {mod : Feijoa.Frontend.ModName} {decl : Feijoa.Frontend.Name}
      {sp sp1 : Feijoa.Frontend.Span} {st : Feijoa.Frontend.V2.ElabState}
      {syms : List Feijoa.Frontend.SymEntry} {curMod : Feijoa.Frontend.ModName}
      {impMods : List Feijoa.Frontend.ModName}
      {lctx dNames tNames : List Feijoa.Frontend.Name}
      {t : Feijoa.Frontend.V2.ETm} {s : Feijoa.Frontend.SExpr}
      {ty : Feijoa.Syntax.Ty dNames.length tNames.length},
      Feijoa.Frontend.V2.etmToSExpr fuel mod decl sp st dNames tNames t = .ok s →
      Feijoa.Frontend.elabTy syms curMod impMods lctx sp1 dNames tNames s = .ok ty →
      Feijoa.Frontend.V2.ETmMatchesTy syms curMod impMods dNames.length tNames.length t ty :=
  @Feijoa.Frontend.V2.etmToSExpr_elabTy_binding

example :
    ∀ {fuel : Nat} {mod : Feijoa.Frontend.ModName} {decl : Feijoa.Frontend.Name}
      {sp sp1 : Feijoa.Frontend.Span} {st : Feijoa.Frontend.V2.ElabState}
      {syms : List Feijoa.Frontend.SymEntry} {curMod : Feijoa.Frontend.ModName}
      {impMods : List Feijoa.Frontend.ModName}
      {lctx dNames tNames : List Feijoa.Frontend.Name}
      {t : Feijoa.Frontend.V2.ETm} {s : Feijoa.Frontend.SExpr}
      {tm : Feijoa.Syntax.Tm dNames.length tNames.length},
      Feijoa.Frontend.V2.etmToSExpr fuel mod decl sp st dNames tNames t = .ok s →
      Feijoa.Frontend.elabTm syms curMod impMods lctx sp1 dNames tNames s = .ok tm →
      Feijoa.Frontend.V2.ETmMatchesTm syms curMod impMods dNames.length tNames.length t tm :=
  @Feijoa.Frontend.V2.etmToSExpr_elabTm_binding

#print axioms Feijoa.Frontend.V2.lexChars_prettySModuleChars
#print axioms Feijoa.Frontend.V2.parseChars_prettySModuleChars
#print axioms Feijoa.Frontend.V2.prettySModuleCheckedChars_roundTrip
#print axioms Feijoa.Frontend.V2.lookupLocal_val_eq_lookupNameIdx
#print axioms Feijoa.Frontend.V2.sexprToETm_etmToSExpr
#print axioms Feijoa.Frontend.V2.etmToSExpr_elabTy_binding
#print axioms Feijoa.Frontend.V2.etmToSExpr_elabTm_binding

/-! ## Issue #221: Per-Document LSP Transitive Import Resolution & Batch Parity -/

example :
    ∀ {Mod Key Path RealPath Uri Err : Type} [DecidableEq Key]
      (keyOf : Mod → Key) (limit : Nat)
      (resolve₁ resolve₂ : Key → Feijoa.CLI.ResolveImportResult Path RealPath Key)
      (readContent₁ readContent₂ : Key → Path → Option String → Except Err String)
      (parseImps : String → List Mod)
      (mkUri : RealPath → Uri)
      (mkAmbigErr : Mod → Path → Path → Err)
      (mkLimitErr : Nat → Mod → Err)
      (Reach : Key → Prop),
      (∀ k, Reach k → resolve₁ k = resolve₂ k) →
      (∀ k p oc, Reach k → readContent₁ k p oc = readContent₂ k p oc) →
      (∀ k path entry content, Reach k →
        (resolve₁ k = .offered path entry ∨ resolve₁ k = .nonOfferFallback path entry) →
        readContent₁ k path entry.content? = .ok content →
        ∀ imp ∈ parseImps content, Reach (keyOf imp)) →
      ∀ (rem : Nat) (worklist : List Mod) (seen : List Key) (loaded : List (Key × (Uri × String))),
        (∀ imp ∈ worklist, Reach (keyOf imp)) →
        Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve₁ readContent₁ parseImps mkUri
          mkAmbigErr mkLimitErr rem worklist seen loaded =
        Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve₂ readContent₂ parseImps mkUri
          mkAmbigErr mkLimitErr rem worklist seen loaded :=
  @Feijoa.CLI.loadTransitiveImportsFrom_unreached_congr

example :
    ∀ {Mod Key Path RealPath Uri Err : Type} [DecidableEq Key]
      (keyOf : Mod → Key) (limit rem : Nat)
      (resolve : Key → Feijoa.CLI.ResolveImportResult Path RealPath Key)
      (readContent : Key → Path → Option String → Except Err String)
      (parseImps : String → List Mod)
      (mkUri : RealPath → Uri)
      (mkAmbigErr : Mod → Path → Path → Err)
      (mkLimitErr : Nat → Mod → Err)
      {worklist : List Mod} {seen : List Key} {loaded : List (Key × (Uri × String))}
      {imp : Mod} {rest : List Mod} {ambMod : Key}
      {p1 p2 : Path} {e1 e2 : Feijoa.CLI.FileEntry RealPath},
      Feijoa.CLI.dropSeenImportsBy keyOf seen worklist = imp :: rest →
      resolve (keyOf imp) = .ambiguous ambMod (p1, e1) (p2, e2) →
      Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve readContent parseImps mkUri
        mkAmbigErr mkLimitErr (rem + 1) worklist seen loaded =
      .error (mkAmbigErr imp p1 p2) :=
  @Feijoa.CLI.loadTransitiveImportsFrom_ambiguous_head

example :
    ∀ {Mod Key Path RealPath Uri Err : Type} [DecidableEq Key]
      (keyOf : Mod → Key) (limit rem : Nat)
      (resolve : Key → Feijoa.CLI.ResolveImportResult Path RealPath Key)
      (readContent : Key → Path → Option String → Except Err String)
      (parseImps : String → List Mod)
      (mkUri : RealPath → Uri)
      (mkAmbigErr : Mod → Path → Path → Err)
      (mkLimitErr : Nat → Mod → Err)
      (imps : List Mod) (rootKey : Key) (rootVal : Uri × String),
      let lspRes := Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve readContent parseImps
        mkUri mkAmbigErr mkLimitErr rem imps [rootKey] []
      let batchRes := Feijoa.CLI.loadTransitiveImportsFrom (m := Id) keyOf limit resolve readContent parseImps
        mkUri mkAmbigErr mkLimitErr rem imps [rootKey] [(rootKey, rootVal)]
      batchRes = lspRes.map (· ++ [(rootKey, rootVal)]) ∧
        ∀ loaded, lspRes = .ok loaded →
          ∀ k, ((loaded ++ [(rootKey, rootVal)]).find? (fun p => decide (p.1 = k))).map (fun p => p.2.2) =
            (if k = rootKey then some rootVal.2
             else (loaded.find? (fun p => decide (p.1 = k))).map (fun p => p.2.2)) :=
  @Feijoa.CLI.loadTransitiveImportsFrom_batch_lsp_agrees

#print axioms Feijoa.CLI.loadTransitiveImportsFrom_unreached_congr
#print axioms Feijoa.CLI.loadTransitiveImportsFrom_ambiguous_head
#print axioms Feijoa.CLI.loadTransitiveImportsFrom_batch_lsp_agrees

end Feijoa.Audit
