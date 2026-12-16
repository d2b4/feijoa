import Feijoa.Cost.Subst
import Feijoa.Cost.Size
import Feijoa.Syntax.FastSubst.Reducts

/-!
# Step counts proved on the HIT and cubical reducts' sources (`Feijoa.Cost.Reducts`, issue #124)

The reducts of `Feijoa.Syntax.FastSubst.Reducts` that the extraction reducer `extWhnfTm` calls,
the `Glue` and `U` reducts and their equivalence helpers included, are the `Id` runs of their
`MonadTick` sources. Run in
`Cost`, the same sources count their ticks. Below, `w X` stands for `X.size + X.cofSize`, the
count of one shift or dimension substitution of `X`:
- `_val`: each counted run returns production's reduct;
- `_cost`: a reduct that only shifts and substitutes dimensions takes exactly one step plus `w X`
  per pass over an input `X` (for example `1 + 2 * w A` for `comSuspReductFast`);
- `_cost_le`: a reduct that also substitutes a term into a motive `C` takes at most the linear part
  plus `C.size * (k + 1)`, where `k` bounds the substituted terms' `w` in terms of the inputs. So
  every reduct takes time at most quadratic in its inputs' `size + cofSize`.

`fhcomFillFast_weight` gives the `w` of the filler the `fhcom` reducts substitute. The `Glue` and
`U` reducts substitute no term, so their counts are exact: `comGlueReductFast` and
`comUReductFast` take a linear number of steps, through the exact counts of the helpers they call
(`hfiberFast`, `isContrFast`, `isEquivTyFast`, `idEquivFast`, `glueToFiberFast`,
`contrExtendFast`, `wglueFast`, `icomGlueFast`, `Tm.hcomFast`) and the `_weight` theorems for the
helpers whose result another pass walks. `equivTyFast`, which conversion calls, is counted too.

The calls the counts leave out are those of `Feijoa/Cost/Subst.lean` (`Dim.dshiftAt`, and the
dimension a `FastDSub` puts in place) and the constructors, which take constant time.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/


namespace Feijoa.Syntax

/-- The counted passes' values and counts, as `simp` lemmas for the reducts below. -/
macro "reduct_cost_simp" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Cost.bind_cost, Cost.bind_val, Cost.pure_cost, Cost.pure_val, Cost.tick_cost,
      Ty.tshiftFastM_cost, Tm.tshiftFastM_cost, Ty.dshiftFastM_cost, Tm.dshiftFastM_cost,
      Ty.dsubstFastM_cost, Tm.dsubstFastM_cost, Cof.dshiftFastM_cost, Cof.dsubst1FastM_cost,
      Ty.tshiftFastM_val, Tm.tshiftFastM_val, Ty.dshiftFastM_val, Tm.dshiftFastM_val,
      Ty.dsubstFastM_val, Tm.dsubstFastM_val, Ty.tsubstFastM_val, Tm.tsubstFastM_val,
      Cof.dshiftFastM_val, Cof.dsubst1FastM_val,
      Ty.tshiftFast_size, Ty.tshiftFast_cofSize, Tm.tshiftFast_size, Tm.tshiftFast_cofSize,
      Ty.dshiftFast_size, Ty.dshiftFast_cofSize, Tm.dshiftFast_size, Tm.dshiftFast_cofSize,
      Ty.dsubstFast_size, Ty.dsubstFast_cofSize, Tm.dsubstFast_size, Tm.dsubstFast_cofSize,
      Cof.dshiftFast_size, Cof.dsubst1Fast_size,
      FastTSub.weight, Tm.coe, Tm.size, Tm.cofSize, Ty.size, Ty.cofSize, Cof.size] $(loc)?)

theorem fhcomFillFastM_cost {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    (fhcomFillFastM (m := Cost) A r φ t b).cost =
      1 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) := by
  simp only [fhcomFillFastM]; reduct_cost_simp; omega

theorem fhcomFillFastM_val {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    (fhcomFillFastM (m := Cost) A r φ t b).val = fhcomFillFast A r φ t b := by
  simp only [fhcomFillFastM]; reduct_cost_simp; rfl

theorem fhcomFillFast_weight {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    (fhcomFillFast A r φ t b).size + (fhcomFillFast A r φ t b).cofSize =
      1 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) := by
  rw [← fhcomFillFastM_val]; simp only [fhcomFillFastM]; reduct_cost_simp; omega

theorem coeQuotEqRLineFastM_val {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLineFastM (m := Cost) A R r a0 a1).val = coeQuotEqRLineFast A R r a0 a1 := by
  simp only [coeQuotEqRLineFastM]; reduct_cost_simp; rfl

theorem coeQuotEqRLineFastM_cost_le {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    (coeQuotEqRLineFastM (m := Cost) A R r a0 a1).cost ≤
      1 + (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) +
        R.size * (2 * (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + 7) := by
  simp only [coeQuotEqRLineFastM]; reduct_cost_simp
  have h := Ty.tsubstFastM_cost_le (.pair2 (Tm.coe (A.dsubstFast .wk1) r.dshiftFast (.var 0) a0.dshiftFast) (Tm.coe (A.dsubstFast .wk1) r.dshiftFast (.var 0) a1.dshiftFast)) R
  reduct_cost_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ 2 * (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + 7 by omega))
  omega

/-- `reduct_cost_simp` with the counted fill's value, count and weight. -/
macro "reduct_simp" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (reduct_cost_simp $(loc)?; try simp only [fhcomFillFastM_cost, fhcomFillFastM_val,
      fhcomFillFast_weight, coeQuotEqRLineFastM_val] $(loc)?; try reduct_cost_simp $(loc)?))

theorem comPiReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReductFastM (m := Cost) A B r r' φ t b).val = comPiReductFast A B r r' φ t b := by
  simp only [comPiReductFastM]; reduct_simp; rfl

theorem comPiReductFastM_cost_le {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comPiReductFastM (m := Cost) A B r r' φ t b).cost ≤
      1 + 3 * (A.size + A.cofSize) + (t.size + t.cofSize) + (b.size + b.cofSize) +
        B.size * (A.size + A.cofSize + 5) := by
  simp only [comPiReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (FastTSub.replace0
    (Tm.coe (A.tshiftFast.dsubstFast .wk1) r'.dshiftFast (.var 0) (.var 0))) B
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ A.size + A.cofSize + 5 by omega))
  omega


theorem comSigmaReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReductFastM (m := Cost) A B r r' φ t b).val = comSigmaReductFast A B r r' φ t b := by
  simp only [comSigmaReductFastM]; reduct_simp; rfl

theorem comSigmaReductFastM_cost_le {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (comSigmaReductFastM (m := Cost) A B r r' φ t b).cost ≤
      1 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) +
        B.size * ((A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) + 4) := by
  simp only [comSigmaReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.single (.com (A.dsubstFast .wk1) r.dshiftFast (.var 0) φ.dshiftFast (.fst (t.dsubstFast .wk1)) (.fst b.dshiftFast))) B
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (b.size + b.cofSize) + 4 by omega))
  omega

theorem s1RecFhcomReductFastM_val {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReductFastM (m := Cost) C b l r r' φ t a).val = s1RecFhcomReductFast C b l r r' φ t a := by
  simp only [s1RecFhcomReductFastM]; reduct_simp; rfl

theorem s1RecFhcomReductFastM_cost_le {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (s1RecFhcomReductFastM (m := Cost) C b l r r' φ t a).cost ≤
      3 + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (b.size + b.cofSize) + (l.size + l.cofSize) +
        C.size * (φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) := by
  simp only [s1RecFhcomReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.single (fhcomFillFast .s1 r φ t a)) C.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3 by omega))
  omega

theorem suspRecFhcomReductFastM_val {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReductFastM (m := Cost) A C nTerm sTerm m r r' φ t a).val = suspRecFhcomReductFast A C nTerm sTerm m r r' φ t a := by
  simp only [suspRecFhcomReductFastM]; reduct_simp; rfl

theorem suspRecFhcomReductFastM_cost_le {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (suspRecFhcomReductFastM (m := Cost) A C nTerm sTerm m r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (nTerm.size + nTerm.cofSize) + (sTerm.size + sTerm.cofSize) + (m.size + m.cofSize) +
        C.size * ((A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) := by
  simp only [suspRecFhcomReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.single (fhcomFillFast (.susp A) r φ t a)) C.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3 by omega))
  omega

theorem comSuspReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReductFastM (m := Cost) A r r' φ u b).val = comSuspReductFast A r r' φ u b := by
  simp only [comSuspReductFastM]; reduct_simp; rfl

theorem comSuspReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comSuspReductFastM (m := Cost) A r r' φ u b).cost = 1 + 2 * (A.size + A.cofSize) := by
  simp only [comSuspReductFastM]; reduct_simp; omega

theorem coeSuspFhcomReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReductFastM (m := Cost) A r r' s s' ψ v c).val = coeSuspFhcomReductFast A r r' s s' ψ v c := by
  simp only [coeSuspFhcomReductFastM]; reduct_simp; rfl

theorem coeSuspFhcomReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeSuspFhcomReductFastM (m := Cost) A r r' s s' ψ v c).cost = 1 + 2 * (A.size + A.cofSize) := by
  simp only [coeSuspFhcomReductFastM]; reduct_simp; omega

theorem truncRecFhcomReductFastM_val {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReductFastM (m := Cost) A C f sq r r' φ t a).val = truncRecFhcomReductFast A C f sq r r' φ t a := by
  simp only [truncRecFhcomReductFastM]; reduct_simp; rfl

theorem truncRecFhcomReductFastM_cost_le {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (truncRecFhcomReductFastM (m := Cost) A C f sq r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (sq.size + sq.cofSize) +
        C.size * ((A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) := by
  simp only [truncRecFhcomReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.single (fhcomFillFast (.trunc A) r φ t a)) C.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ (A.size + A.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3 by omega))
  omega

theorem comTruncReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReductFastM (m := Cost) A r r' φ u b).val = comTruncReductFast A r r' φ u b := by
  simp only [comTruncReductFastM]; reduct_simp; rfl

theorem comTruncReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comTruncReductFastM (m := Cost) A r r' φ u b).cost = 1 + 2 * (A.size + A.cofSize) := by
  simp only [comTruncReductFastM]; reduct_simp; omega

theorem coeTruncFhcomReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReductFastM (m := Cost) A r r' s s' ψ v c).val = coeTruncFhcomReductFast A r r' s s' ψ v c := by
  simp only [coeTruncFhcomReductFastM]; reduct_simp; rfl

theorem coeTruncFhcomReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeTruncFhcomReductFastM (m := Cost) A r r' s s' ψ v c).cost = 1 + 2 * (A.size + A.cofSize) := by
  simp only [coeTruncFhcomReductFastM]; reduct_simp; omega

theorem comIdReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReductFastM (m := Cost) A a0 a1 r r' φ u b).val = comIdReductFast A a0 a1 r r' φ u b := by
  simp only [comIdReductFastM]; reduct_simp; rfl

theorem comIdReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comIdReductFastM (m := Cost) A a0 a1 r r' φ u b).cost = 1 + 2 * ((A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize)) := by
  simp only [comIdReductFastM]; reduct_simp; omega

theorem coeIdIdInReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReductFastM (m := Cost) A a0 a1 r r' φ p).val = coeIdIdInReductFast A a0 a1 r r' φ p := by
  simp only [coeIdIdInReductFastM]; reduct_simp; rfl

theorem coeIdIdInReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (p : Tm d n) :
    (coeIdIdInReductFastM (m := Cost) A a0 a1 r r' φ p).cost = 1 + (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + (p.size + p.cofSize) := by
  simp only [coeIdIdInReductFastM]; reduct_simp; omega

theorem coeIdFhcomReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReductFastM (m := Cost) A a0 a1 r r' s s' ψ v c).val = coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c := by
  simp only [coeIdFhcomReductFastM]; reduct_simp; rfl

theorem coeIdFhcomReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeIdFhcomReductFastM (m := Cost) A a0 a1 r r' s s' ψ v c).cost = 1 + 2 * ((A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize)) := by
  simp only [coeIdFhcomReductFastM]; reduct_simp; omega

theorem idRecIdInReductFastM_val {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReductFastM (m := Cost) A a0 C dTerm φ p).val = idRecIdInReductFast A a0 C dTerm φ p := by
  simp only [idRecIdInReductFastM]; reduct_simp; rfl

theorem idRecIdInReductFastM_cost_le {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    (idRecIdInReductFastM (m := Cost) A a0 C dTerm φ p).cost ≤
      16 + 5 * φ.size + 4 * (A.size + A.cofSize) + 5 * (a0.size + a0.cofSize) + 4 * (p.size + p.cofSize) + (C.size + C.cofSize) + (dTerm.size + dTerm.cofSize) +
        C.size * (2 * (A.size + A.cofSize) + 4 * (a0.size + a0.cofSize) + 2 * (p.size + p.cofSize) + 5 * φ.size + 25) := by
  simp only [idRecIdInReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le
    (let φi : Cof (d + 1) := .cor φ.dshiftFast (.ceq (.var 0) .zero)
     let hh : Tm (d + 2) n :=
       .com A.dshiftFast.dshiftFast.dshiftFast .zero (.var 0)
         (.cor φi.dshiftFast (.ceq (.var 1) .one))
         (.split φi.dshiftFast.dshiftFast a0.dshiftFast.dshiftFast.dshiftFast
           (Cof.ceq (d := d + 2) (.var 1) .one).dshiftFast (.papp p.dshiftFast.dshiftFast.dshiftFast (.var 0)))
         a0.dshiftFast.dshiftFast
     FastTSub.pair2 (hh.dsubstFast (.single .one)) (.idIn φi (.plam hh))) C.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ 2 * (A.size + A.cofSize) + 4 * (a0.size + a0.cofSize) + 2 * (p.size + p.cofSize) + 5 * φ.size + 25 by omega))
  clear h
  generalize (Ty.tsubstFastM (m := Cost) _ C.dshiftFast).cost = X at this ⊢
  omega

theorem idRecFhcomReductFastM_val {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReductFastM (m := Cost) A a0 a1 C dTerm r r' φ t a).val = idRecFhcomReductFast A a0 a1 C dTerm r r' φ t a := by
  simp only [idRecFhcomReductFastM]; reduct_simp; rfl

theorem idRecFhcomReductFastM_cost_le {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2)) (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (idRecFhcomReductFastM (m := Cost) A a0 a1 C dTerm r r' φ t a).cost ≤
      3 + 2 * (A.size + A.cofSize) + 2 * (a0.size + a0.cofSize) + 2 * (a1.size + a1.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (dTerm.size + dTerm.cofSize) +
        C.size * ((A.size + A.cofSize) + (a0.size + a0.cofSize) + 2 * (a1.size + a1.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) := by
  simp only [idRecFhcomReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.pair2 a1.dshiftFast (fhcomFillFast (.id A a0 a1) r φ t a)) C.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ (A.size + A.cofSize) + (a0.size + a0.cofSize) + 2 * (a1.size + a1.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3 by omega))
  omega

theorem quotRecTruncReductFastM_val {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReductFastM (m := Cost) C f eq tr x y p q r s).val = quotRecTruncReductFast C f eq tr x y p q r s := by
  simp only [quotRecTruncReductFastM]; reduct_simp; rfl

theorem quotRecTruncReductFastM_cost {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    (quotRecTruncReductFastM (m := Cost) C f eq tr x y p q r s).cost = 1 + (C.size + C.cofSize) + (f.size + f.cofSize) + (eq.size + eq.cofSize) + (tr.size + tr.cofSize) + (p.size + p.cofSize) + (q.size + q.cofSize) := by
  simp only [quotRecTruncReductFastM]; reduct_simp; omega

theorem quotRecFhcomReductFastM_val {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReductFastM (m := Cost) A R C f eq tr r r' φ t a).val = quotRecFhcomReductFast A R C f eq tr r r' φ t a := by
  simp only [quotRecFhcomReductFastM]; reduct_simp; rfl

theorem quotRecFhcomReductFastM_cost_le {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (quotRecFhcomReductFastM (m := Cost) A R C f eq tr r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + (R.size + R.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (eq.size + eq.cofSize) + (tr.size + tr.cofSize) +
        C.size * ((A.size + A.cofSize) + (R.size + R.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) := by
  simp only [quotRecFhcomReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.single (fhcomFillFast (.quot A R) r φ t a)) C.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ (A.size + A.cofSize) + (R.size + R.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3 by omega))
  omega

theorem coeQuotEqReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReductFastM (m := Cost) A R r r' a0 a1 rel s).val = coeQuotEqReductFast A R r r' a0 a1 rel s := by
  simp only [coeQuotEqReductFastM]; reduct_simp; rfl

theorem coeQuotEqReductFastM_cost_le {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    (coeQuotEqReductFastM (m := Cost) A R r r' a0 a1 rel s).cost ≤
      2 + (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) +
        R.size * (2 * (A.size + A.cofSize) + (a0.size + a0.cofSize) + (a1.size + a1.cofSize) + 7) := by
  simp only [coeQuotEqReductFastM]; reduct_simp
  have h := coeQuotEqRLineFastM_cost_le A R r a0 a1
  omega

theorem coeQuotTruncReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReductFastM (m := Cost) A R t0 t1 x y p q r s).val = coeQuotTruncReductFast A R t0 t1 x y p q r s := by
  simp only [coeQuotTruncReductFastM]; reduct_simp; rfl

theorem coeQuotTruncReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    (coeQuotTruncReductFastM (m := Cost) A R t0 t1 x y p q r s).cost = 1 + (A.size + A.cofSize) + (R.size + R.cofSize) + (p.size + p.cofSize) + (q.size + q.cofSize) := by
  simp only [coeQuotTruncReductFastM]; reduct_simp; omega

theorem comQuotReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReductFastM (m := Cost) A R r r' φ u b).val = comQuotReductFast A R r r' φ u b := by
  simp only [comQuotReductFastM]; reduct_simp; rfl

theorem comQuotReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comQuotReductFastM (m := Cost) A R r r' φ u b).cost = 1 + 2 * ((A.size + A.cofSize) + (R.size + R.cofSize)) := by
  simp only [comQuotReductFastM]; reduct_simp; omega

theorem coeQuotFhcomReductFastM_val {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReductFastM (m := Cost) A R r r' s s' ψ v c).val = coeQuotFhcomReductFast A R r r' s s' ψ v c := by
  simp only [coeQuotFhcomReductFastM]; reduct_simp; rfl

theorem coeQuotFhcomReductFastM_cost {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coeQuotFhcomReductFastM (m := Cost) A R r r' s s' ψ v c).cost = 1 + 2 * ((A.size + A.cofSize) + (R.size + R.cofSize)) := by
  simp only [coeQuotFhcomReductFastM]; reduct_simp; omega

theorem pushoutRecFhcomReductFastM_val {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReductFastM (m := Cost) A B C f g M fl fr fg r r' φ t a).val = pushoutRecFhcomReductFast A B C f g M fl fr fg r r' φ t a := by
  simp only [pushoutRecFhcomReductFastM]; reduct_simp; rfl

theorem pushoutRecFhcomReductFastM_cost_le {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    (pushoutRecFhcomReductFastM (m := Cost) A B C f g M fl fr fg r r' φ t a).cost ≤
      3 + (A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + (M.size + M.cofSize) + (fl.size + fl.cofSize) + (fr.size + fr.cofSize) + (fg.size + fg.cofSize) +
        M.size * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3) := by
  simp only [pushoutRecFhcomReductFastM]; reduct_simp
  have h := Ty.tsubstFastM_cost_le (.single (fhcomFillFast (.pushout A B C f g) r φ t a)) M.dshiftFast
  reduct_simp at h
  have := Nat.le_trans h (Nat.mul_le_mul_left _ (show _ ≤ (A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize) + φ.size + (t.size + t.cofSize) + (a.size + a.cofSize) + 3 by omega))
  omega

theorem coePushoutGlueReductFastM_val {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReductFastM (m := Cost) A B C f g r r' c s).val = coePushoutGlueReductFast A B C f g r r' c s := by
  simp only [coePushoutGlueReductFastM]; reduct_simp; rfl

theorem coePushoutGlueReductFastM_cost {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    (coePushoutGlueReductFastM (m := Cost) A B C f g r r' c s).cost = 1 + 2 * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize)) + (f.size + f.cofSize) + (g.size + g.cofSize) + (c.size + c.cofSize) := by
  simp only [coePushoutGlueReductFastM]; reduct_simp; omega

theorem comPushoutReductFastM_val {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReductFastM (m := Cost) A B C f g r r' φ u b).val = comPushoutReductFast A B C f g r r' φ u b := by
  simp only [comPushoutReductFastM]; reduct_simp; rfl

theorem comPushoutReductFastM_cost {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    (comPushoutReductFastM (m := Cost) A B C f g r r' φ u b).cost = 1 + 2 * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize)) := by
  simp only [comPushoutReductFastM]; reduct_simp; omega

theorem coePushoutFhcomReductFastM_val {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReductFastM (m := Cost) A B C f g r r' s s' ψ v c).val = coePushoutFhcomReductFast A B C f g r r' s s' ψ v c := by
  simp only [coePushoutFhcomReductFastM]; reduct_simp; rfl

theorem coePushoutFhcomReductFastM_cost {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    (coePushoutFhcomReductFastM (m := Cost) A B C f g r r' s s' ψ v c).cost = 1 + 2 * ((A.size + A.cofSize) + (B.size + B.cofSize) + (C.size + C.cofSize) + (f.size + f.cofSize) + (g.size + g.cofSize)) := by
  simp only [coePushoutFhcomReductFastM]; reduct_simp; omega

/-! ## The `Glue`/`U` reducts and the equivalence terms they build -/

theorem Tm.hcomFastM_val {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) : (Tm.hcomFastM (m := Cost) A r r' φ t b).val = Tm.hcomFast A r r' φ t b := by
  simp only [Tm.hcomFastM]; reduct_simp; rfl

theorem Tm.hcomFastM_cost {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) : (Tm.hcomFastM (m := Cost) A r r' φ t b).cost = 1 + (A.size + A.cofSize) := by
  simp only [Tm.hcomFastM]; reduct_simp; omega

theorem hfiberFastM_val {d n : Nat} (A B : Ty d n) (fn b : Tm d n) :
    (hfiberFastM (m := Cost) A B fn b).val = hfiberFast A B fn b := by
  simp only [hfiberFastM]; reduct_simp; rfl

theorem hfiberFastM_cost {d n : Nat} (A B : Ty d n) (fn b : Tm d n) :
    (hfiberFastM (m := Cost) A B fn b).cost =
      1 + 2 * (B.size + B.cofSize) + (fn.size + fn.cofSize) + (b.size + b.cofSize) := by
  simp only [hfiberFastM]; reduct_simp; omega

theorem hfiberFast_weight {d n : Nat} (A B : Ty d n) (fn b : Tm d n) :
    (hfiberFast A B fn b).size + (hfiberFast A B fn b).cofSize =
      4 + (A.size + A.cofSize) + (B.size + B.cofSize) + (fn.size + fn.cofSize) +
        (b.size + b.cofSize) := by
  rw [← hfiberFastM_val]; simp only [hfiberFastM]; reduct_simp; omega

theorem isContrFastM_val {d n : Nat} (C : Ty d n) :
    (isContrFastM (m := Cost) C).val = isContrFast C := by
  simp only [isContrFastM]; reduct_simp; rfl

theorem isContrFastM_cost {d n : Nat} (C : Ty d n) :
    (isContrFastM (m := Cost) C).cost = 1 + 4 * (C.size + C.cofSize) := by
  simp only [isContrFastM]; reduct_simp; omega

theorem glueToFiberFastM_val {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    (glueToFiberFastM (m := Cost) α f B g).val = glueToFiberFast α f B g := by
  simp only [glueToFiberFastM]; reduct_simp; rfl

theorem glueToFiberFastM_cost {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    (glueToFiberFastM (m := Cost) α f B g).cost =
      2 + α.size + (f.size + f.cofSize) + (B.size + B.cofSize) + (g.size + g.cofSize) := by
  simp only [glueToFiberFastM]; reduct_simp; omega

theorem glueToFiberFast_weight {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    (glueToFiberFast α f B g).size + (glueToFiberFast α f B g).cofSize =
      3 + α.size + (f.size + f.cofSize) + (B.size + B.cofSize) + 2 * (g.size + g.cofSize) := by
  rw [← glueToFiberFastM_val]; simp only [glueToFiberFastM]; reduct_simp; omega

theorem contrExtendFastM_val {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    (contrExtendFastM (m := Cost) A contr β x).val = contrExtendFast A contr β x := by
  simp only [contrExtendFastM]; reduct_simp; rfl

theorem contrExtendFastM_cost {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    (contrExtendFastM (m := Cost) A contr β x).cost =
      2 + (A.size + A.cofSize) + (contr.size + contr.cofSize) + (x.size + x.cofSize) := by
  simp only [contrExtendFastM]; reduct_simp; omega

theorem contrExtendFast_weight {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    (contrExtendFast A contr β x).size + (contrExtendFast A contr β x).cofSize =
      5 + (A.size + A.cofSize) + 2 * (contr.size + contr.cofSize) + β.size +
        (x.size + x.cofSize) := by
  rw [← contrExtendFastM_val]; simp only [contrExtendFastM]; reduct_simp; omega

theorem wglueFastM_val {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) :
    (wglueFastM (m := Cost) α T f B h b β g).val = wglueFast α T f B h b β g := by
  simp only [wglueFastM]; reduct_simp; rfl

theorem wglueFastM_cost {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) :
    (wglueFastM (m := Cost) α T f B h b β g).cost =
      3 + 2 * α.size + β.size + 2 * (B.size + B.cofSize) + (f.size + f.cofSize) +
        (h.size + h.cofSize) + (g.size + g.cofSize) := by
  simp only [wglueFastM]; reduct_simp; omega

/-- `reduct_simp` with the counted equivalence helpers' values, counts and weights. -/
macro "glue_simp" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (reduct_simp $(loc)?; try simp only [Tm.hcomFastM_val, Tm.hcomFastM_cost,
      hfiberFastM_val, hfiberFastM_cost, hfiberFast_weight, isContrFastM_val, isContrFastM_cost,
      glueToFiberFastM_val, glueToFiberFastM_cost, glueToFiberFast_weight,
      contrExtendFastM_val, contrExtendFastM_cost, contrExtendFast_weight,
      wglueFastM_val, wglueFastM_cost] $(loc)?; try reduct_cost_simp $(loc)?))

theorem isEquivTyFastM_val {d n : Nat} (A B : Ty d n) (fn : Tm d n) :
    (isEquivTyFastM (m := Cost) A B fn).val = isEquivTyFast A B fn := by
  simp only [isEquivTyFastM]; glue_simp; rfl

theorem isEquivTyFastM_cost {d n : Nat} (A B : Ty d n) (fn : Tm d n) :
    (isEquivTyFastM (m := Cost) A B fn).cost =
      24 + 5 * (A.size + A.cofSize) + 7 * (B.size + B.cofSize) + 6 * (fn.size + fn.cofSize) := by
  simp only [isEquivTyFastM]; glue_simp; omega

theorem idEquivFastM_val {d n : Nat} (A : Ty d n) :
    (idEquivFastM (m := Cost) A).val = idEquivFast A := by
  simp only [idEquivFastM]; glue_simp; rfl

theorem idEquivFastM_cost {d n : Nat} (A : Ty d n) :
    (idEquivFastM (m := Cost) A).cost = 22 + 10 * (A.size + A.cofSize) := by
  simp only [idEquivFastM]; glue_simp; omega

theorem icomGlueFastM_val {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (icomGlueFastM (m := Cost) α T f B r r' c t b).val = icomGlueFast α T f B r r' c t b := by
  simp only [icomGlueFastM]; glue_simp; rfl

theorem icomGlueFastM_cost {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    (icomGlueFastM (m := Cost) α T f B r r' c t b).cost =
      71 + 19 * α.size + 14 * c.size + 3 * (T.size + T.cofSize) + 24 * (f.size + f.cofSize) +
        29 * (B.size + B.cofSize) + 13 * (t.size + t.cofSize) + 12 * (b.size + b.cofSize) := by
  simp only [icomGlueFastM]; glue_simp; omega

/-- `glue_simp` with the values and counts of `isEquivTyFast`, `idEquivFast` and `icomGlueFast`. -/
macro "equiv_simp" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (reduct_simp $(loc)?; try simp only [Tm.hcomFastM_val, Tm.hcomFastM_cost,
      hfiberFastM_val, hfiberFastM_cost, hfiberFast_weight, isContrFastM_val, isContrFastM_cost,
      glueToFiberFastM_val, glueToFiberFastM_cost, glueToFiberFast_weight,
      contrExtendFastM_val, contrExtendFastM_cost, contrExtendFast_weight,
      wglueFastM_val, wglueFastM_cost, isEquivTyFastM_val, isEquivTyFastM_cost, idEquivFastM_val,
      idEquivFastM_cost, icomGlueFastM_val, icomGlueFastM_cost] $(loc)?; try reduct_cost_simp $(loc)?))

theorem equivTyFastM_val {d n : Nat} (A B : Ty d n) :
    (equivTyFastM (m := Cost) A B).val = equivTyFast A B := by
  simp only [equivTyFastM]; equiv_simp; rfl

theorem equivTyFastM_cost {d n : Nat} (A B : Ty d n) :
    (equivTyFastM (m := Cost) A B).cost =
      31 + 6 * (A.size + A.cofSize) + 8 * (B.size + B.cofSize) := by
  simp only [equivTyFastM]; equiv_simp; omega

theorem comGlueReductFastM_val {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n)
    (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    (comGlueReductFastM (m := Cost) α T f B r r' c t b).val =
      comGlueReductFast α T f B r r' c t b := by
  simp only [comGlueReductFastM]; equiv_simp; rfl

theorem comGlueReductFastM_cost {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n)
    (f : Tm (d + 1) n) (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    (comGlueReductFastM (m := Cost) α T f B r r' c t b).cost =
      140 + 47 * α.size + 41 * c.size + 17 * (T.size + T.cofSize) + 24 * (f.size + f.cofSize) +
        29 * (B.size + B.cofSize) + 27 * (t.size + t.cofSize) + 26 * (b.size + b.cofSize) := by
  simp only [comGlueReductFastM]; equiv_simp; omega

theorem comUReductFastM_val {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) : (comUReductFastM (m := Cost) r r' α t b).val = comUReductFast r r' α t b := by
  simp only [comUReductFastM]; equiv_simp; rfl

theorem comUReductFastM_cost {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    (comUReductFastM (m := Cost) r r' α t b).cost =
      146 + 38 * (t.size + t.cofSize) + 10 * (b.size + b.cofSize) := by
  simp only [comUReductFastM]; equiv_simp; omega

end Feijoa.Syntax
