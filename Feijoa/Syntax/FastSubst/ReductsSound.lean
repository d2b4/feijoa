import Feijoa.Syntax.FastSubst.Sound
import Feijoa.Syntax.FastSubst.Reducts

/-!
# Soundness of the Zero-Closure Reducts (`Feijoa.Syntax.FastSubst.ReductsSound`, issues #124/#125)

Each `FastSubst` twin in `Feijoa.Syntax.FastSubst.Reducts` equals its declarative counterpart in
`Feijoa.Syntax.Subst` (`*Fast_eq`), strictly within `[propext, Quot.sound]`.
-/

namespace Feijoa.Syntax

/-- Rewrite every zero-closure shorthand the reducts use to its declarative form. -/
macro "fast_reduct_simp" : tactic =>
  `(tactic| simp only [
      Id.run_bind, Id.run_pure, Ty.tshiftFastM_id, Tm.tshiftFastM_id, Ty.dshiftFastM_id,
      Tm.dshiftFastM_id, Ty.dsubstFastM_id, Tm.dsubstFastM_id, Ty.tsubstFastM_id, Tm.tsubstFastM_id,
      Cof.dshiftFastM_id, Cof.dsubst1FastM_id, fhcomFillFastM_id, coeQuotEqRLineFastM_id,
      Tm.hcomFastM_id, hfiberFastM_id, isContrFastM_id, isEquivTyFastM_id, idEquivFastM_id,
      glueToFiberFastM_id, contrExtendFastM_id, wglueFastM_id, icomGlueFastM_id,
      Ty.tshiftFast_eq, Tm.tshiftFast_eq, Ty.dshiftFast_eq, Tm.dshiftFast_eq,
      Dim.dshiftFast_eq, Cof.dshiftFast_eq, Cof.dsubst1Fast_eq,
      Ty.dwk1Fast_eq, Tm.dwk1Fast_eq, Ty.dswap01Fast_eq,
      Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
      Ty.tsubstFast_eq, Tm.tsubstFast_eq, FastTSub.toTSub,
      TSub.head_truncSquash, TSub.head_quotEqSub, TSub.head_quotSetP, TSub.head_quotSetQ,
      TSub.head_quotTruncSub, TSub.head_quotEqL, TSub.head_quotEqR, TSub.head_quotSetX,
      TSub.head_quotSetY, Ty.tsubst_ofRen, Tm.tsubst_ofRen,
      Ty.shiftDT_eq, DSub.shiftAt_zero_zero, Ty.dsubst_id,
      TRen.shiftAt_lift_shift, TRen.shiftAt_shift2, TRen.shiftAt_shift3])

theorem Tm.hcomFast_eq {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    Tm.hcomFast A r r' φ t b = Tm.hcom A r r' φ t b := by
  simp only [Tm.hcomFast, Tm.hcomFastM, Tm.hcom] <;> fast_reduct_simp

theorem comPiReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d)
    (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    comPiReductFast A B r r' φ t b = comPiReduct A B r r' φ t b := by
  simp only [comPiReductFast, comPiReductFastM, comPiReduct] <;> fast_reduct_simp

theorem comSigmaReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1)) (r r' : Dim d)
    (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    comSigmaReductFast A B r r' φ t b = comSigmaReduct A B r r' φ t b := by
  simp only [comSigmaReductFast, comSigmaReductFastM, comSigmaReduct] <;> fast_reduct_simp

theorem comPathPReductFast_eq {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d)
    (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    comPathPReductFast A a0 a1 r r' φ t b = comPathPReduct A a0 a1 r r' φ t b := by
  simp only [comPathPReductFast, comPathPReduct] <;> fast_reduct_simp

theorem fhcomFillFast_eq {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) :
    fhcomFillFast A r φ t b = fhcomFill A r φ t b := by
  simp only [fhcomFillFast, fhcomFillFastM, fhcomFill] <;> fast_reduct_simp

theorem s1RecFhcomReductFast_eq {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    s1RecFhcomReductFast C b l r r' φ t a = s1RecFhcomReduct C b l r r' φ t a := by
  simp only [s1RecFhcomReductFast, s1RecFhcomReductFastM, s1RecFhcomReduct, Id.run_bind, fhcomFillFastM_id, fhcomFillFast_eq] <;> fast_reduct_simp

theorem suspRecFhcomReductFast_eq {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n)
    (m : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    suspRecFhcomReductFast A C nTerm sTerm m r r' φ t a =
      suspRecFhcomReduct A C nTerm sTerm m r r' φ t a := by
  simp only [suspRecFhcomReductFast, suspRecFhcomReductFastM, suspRecFhcomReduct, Id.run_bind, fhcomFillFastM_id, fhcomFillFast_eq] <;> fast_reduct_simp

theorem comSuspReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    comSuspReductFast A r r' φ u b = comSuspReduct A r r' φ u b := by
  simp only [comSuspReductFast, comSuspReductFastM, comSuspReduct] <;> fast_reduct_simp

theorem coeSuspFhcomReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    coeSuspFhcomReductFast A r r' s s' ψ v c = coeSuspFhcomReduct A r r' s s' ψ v c := by
  simp only [coeSuspFhcomReductFast, coeSuspFhcomReductFastM, coeSuspFhcomReduct] <;> fast_reduct_simp

theorem truncSqTyFast_eq {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) :
    truncSqTyFast A C = truncSqTy A C := by
  simp only [truncSqTyFast, truncSqTy] <;> fast_reduct_simp

theorem truncRecFhcomReductFast_eq {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (sq : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    truncRecFhcomReductFast A C f sq r r' φ t a = truncRecFhcomReduct A C f sq r r' φ t a := by
  simp only [truncRecFhcomReductFast, truncRecFhcomReductFastM, truncRecFhcomReduct, Id.run_bind, fhcomFillFastM_id, fhcomFillFast_eq] <;> fast_reduct_simp

theorem comTruncReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) :
    comTruncReductFast A r r' φ u b = comTruncReduct A r r' φ u b := by
  simp only [comTruncReductFast, comTruncReductFastM, comTruncReduct] <;> fast_reduct_simp

theorem coeTruncFhcomReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) :
    coeTruncFhcomReductFast A r r' s s' ψ v c = coeTruncFhcomReduct A r r' s s' ψ v c := by
  simp only [coeTruncFhcomReductFast, coeTruncFhcomReductFastM, coeTruncFhcomReduct] <;> fast_reduct_simp

theorem comIdReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d)
    (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    comIdReductFast A a0 a1 r r' φ u b = comIdReduct A a0 a1 r r' φ u b := by
  simp only [comIdReductFast, comIdReductFastM, comIdReduct] <;> fast_reduct_simp

theorem coeIdIdInReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d)
    (φ : Cof d) (p : Tm d n) :
    coeIdIdInReductFast A a0 a1 r r' φ p = coeIdIdInReduct A a0 a1 r r' φ p := by
  simp only [coeIdIdInReductFast, coeIdIdInReductFastM, coeIdIdInReduct] <;> fast_reduct_simp

theorem coeIdFhcomReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c = coeIdFhcomReduct A a0 a1 r r' s s' ψ v c := by
  simp only [coeIdFhcomReductFast, coeIdFhcomReductFastM, coeIdFhcomReduct] <;> fast_reduct_simp

theorem idRecIdInReductFast_eq {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) :
    idRecIdInReductFast A a0 C dTerm φ p = idRecIdInReduct A a0 C dTerm φ p := by
  simp only [idRecIdInReductFast, idRecIdInReductFastM, idRecIdInReduct] <;> fast_reduct_simp

theorem idRecFhcomReductFast_eq {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    idRecFhcomReductFast A a0 a1 C dTerm r r' φ t a =
      idRecFhcomReduct A a0 a1 C dTerm r r' φ t a := by
  simp only [idRecFhcomReductFast, idRecFhcomReductFastM, idRecFhcomReduct, Id.run_bind, fhcomFillFastM_id, fhcomFillFast_eq] <;> fast_reduct_simp

theorem Tm.reflIdFast_eq {d n : Nat} (a : Tm d n) : Tm.reflIdFast a = Tm.reflId a := by
  simp only [Tm.reflIdFast, Tm.dshiftFast_eq]

theorem hfiberFast_eq {d n : Nat} (A B : Ty d n) (fn b : Tm d n) :
    hfiberFast A B fn b = hfiber A B fn b := by
  simp only [hfiberFast, hfiberFastM, hfiber] <;> fast_reduct_simp

theorem isContrFast_eq {d n : Nat} (C : Ty d n) :
    isContrFast C = isContr C := by
  simp only [isContrFast, isContrFastM, isContr] <;> fast_reduct_simp

theorem isEquivTyFast_eq {d n : Nat} (A B : Ty d n) (fn : Tm d n) :
    isEquivTyFast A B fn = isEquivTy A B fn := by
  simp only [isEquivTyFast, isEquivTyFastM, Id.run_bind, Id.run_pure, hfiberFastM_id, isContrFastM_id,
    isEquivTy, hfiberFast_eq, isContrFast_eq] <;> fast_reduct_simp

theorem equivTyFast_eq {d n : Nat} (A B : Ty d n) :
    equivTyFast A B = equivTy A B := by
  simp only [equivTyFast, equivTyFastM, Id.run_bind, Id.run_pure, isEquivTyFastM_id,
    equivTy, isEquivTyFast_eq] <;> fast_reduct_simp

theorem idEquivFast_eq {d n : Nat} (A : Ty d n) :
    idEquivFast A = idEquiv A := by
  simp only [idEquivFast, idEquivFastM, Id.run_bind, Id.run_pure, Tm.hcomFastM_id, hfiberFastM_id,
    idEquiv, Tm.hcomFast_eq, hfiberFast_eq] <;> fast_reduct_simp

theorem glueToFiberFast_eq {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    glueToFiberFast α f B g = glueToFiber α f B g := by
  simp only [glueToFiberFast, glueToFiberFastM, glueToFiber] <;> fast_reduct_simp

theorem contrExtendFast_eq {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    contrExtendFast A contr β x = contrExtend A contr β x := by
  simp only [contrExtendFast, contrExtendFastM, contrExtend] <;> fast_reduct_simp

theorem wglueFast_eq {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n) (h b : Tm d n)
    (β : Cof d) (g : Tm d n) :
    wglueFast α T f B h b β g = wglue α T f B h b β g := by
  simp only [wglueFast, wglueFastM, wglue] <;> fast_reduct_simp

theorem icomGlueFast_eq {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    icomGlueFast α T f B r r' c t b = icomGlue α T f B r r' c t b := by
  simp only [icomGlueFast, icomGlueFastM, Id.run_bind, hfiberFastM_id,
    glueToFiberFastM_id, contrExtendFastM_id, wglueFastM_id,
    icomGlue, hfiberFast_eq, glueToFiberFast_eq, contrExtendFast_eq,
    wglueFast_eq] <;> fast_reduct_simp

theorem comGlueReductFast_eq {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    comGlueReductFast α T f B r r' c t b = comGlueReduct α T f B r r' c t b := by
  simp only [comGlueReductFast, comGlueReductFastM, Id.run_bind, icomGlueFastM_id,
    comGlueReduct, icomGlueFast_eq] <;> fast_reduct_simp

theorem comUReductFast_eq {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    comUReductFast r r' α t b = comUReduct r r' α t b := by
  simp only [comUReductFast, comUReductFastM, Id.run_bind, Id.run_pure, isEquivTyFastM_id, idEquivFastM_id,
    comUReduct, isEquivTyFast_eq, idEquivFast_eq] <;> fast_reduct_simp

theorem quotEqTyFast_eq {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) :
    quotEqTyFast A R C f = quotEqTy A R C f := by
  simp only [quotEqTyFast, quotEqTy] <;> fast_reduct_simp

theorem quotSetTyFast_eq {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) :
    quotSetTyFast A R C = quotSetTy A R C := by
  simp only [quotSetTyFast, quotSetTy] <;> fast_reduct_simp

theorem quotRecTruncReductFast_eq {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (eq tr x y p q : Tm d n) (r s : Dim d) :
    quotRecTruncReductFast C f eq tr x y p q r s = quotRecTruncReduct C f eq tr x y p q r s := by
  simp only [quotRecTruncReductFast, quotRecTruncReductFastM, quotRecTruncReduct] <;> fast_reduct_simp

theorem quotRecFhcomReductFast_eq {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (eq tr : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (a : Tm d n) :
    quotRecFhcomReductFast A R C f eq tr r r' φ t a =
      quotRecFhcomReduct A R C f eq tr r r' φ t a := by
  simp only [quotRecFhcomReductFast, quotRecFhcomReductFastM, quotRecFhcomReduct, Id.run_bind, fhcomFillFastM_id, fhcomFillFast_eq] <;> fast_reduct_simp

theorem coeQuotEqRLineFast_eq {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d)
    (a0 a1 : Tm d n) :
    coeQuotEqRLineFast A R r a0 a1 = coeQuotEqRLine A R r a0 a1 := by
  simp only [coeQuotEqRLineFast, coeQuotEqRLineFastM, coeQuotEqRLine] <;> fast_reduct_simp

theorem coeQuotEqReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) :
    coeQuotEqReductFast A R r r' a0 a1 rel s = coeQuotEqReduct A R r r' a0 a1 rel s := by
  simp only [coeQuotEqReductFast, coeQuotEqReductFastM, coeQuotEqReduct, Id.run_bind, coeQuotEqRLineFastM_id, coeQuotEqRLineFast_eq] <;> fast_reduct_simp

theorem coeQuotTruncReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) :
    coeQuotTruncReductFast A R t0 t1 x y p q r s = coeQuotTruncReduct A R t0 t1 x y p q r s := by
  simp only [coeQuotTruncReductFast, coeQuotTruncReductFastM, coeQuotTruncReduct] <;> fast_reduct_simp

theorem comQuotReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d)
    (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    comQuotReductFast A R r r' φ u b = comQuotReduct A R r r' φ u b := by
  simp only [comQuotReductFast, comQuotReductFastM, comQuotReduct] <;> fast_reduct_simp

theorem coeQuotFhcomReductFast_eq {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    coeQuotFhcomReductFast A R r r' s s' ψ v c = coeQuotFhcomReduct A R r r' s s' ψ v c := by
  simp only [coeQuotFhcomReductFast, coeQuotFhcomReductFastM, coeQuotFhcomReduct] <;> fast_reduct_simp

theorem pushoutRecFhcomReductFast_eq {d n : Nat} (A B C : Ty d n) (f g : Tm d n) (M : Ty d (n + 1))
    (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (a : Tm d n) :
    pushoutRecFhcomReductFast A B C f g M fl fr fg r r' φ t a =
      pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a := by
  simp only [pushoutRecFhcomReductFast, pushoutRecFhcomReductFastM, pushoutRecFhcomReduct,
    Id.run_bind, fhcomFillFastM_id, fhcomFillFast_eq] <;> fast_reduct_simp

theorem coePushoutGlueReductFast_eq {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (c : Tm d n) (s : Dim d) :
    coePushoutGlueReductFast A B C f g r r' c s = coePushoutGlueReduct A B C f g r r' c s := by
  simp only [coePushoutGlueReductFast, coePushoutGlueReductFastM, coePushoutGlueReduct] <;> fast_reduct_simp

theorem comPushoutReductFast_eq {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    comPushoutReductFast A B C f g r r' φ u b = comPushoutReduct A B C f g r r' φ u b := by
  simp only [comPushoutReductFast, comPushoutReductFastM, comPushoutReduct] <;> fast_reduct_simp

theorem coePushoutFhcomReductFast_eq {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    coePushoutFhcomReductFast A B C f g r r' s s' ψ v c =
      coePushoutFhcomReduct A B C f g r r' s s' ψ v c := by
  simp only [coePushoutFhcomReductFast, coePushoutFhcomReductFastM, coePushoutFhcomReduct] <;> fast_reduct_simp

end Feijoa.Syntax

/-- Rewrite every zero-closure reduct and face-context shift to its declarative form, so proofs
    about the kernel and the extractor reason about the reducts of `Feijoa.Syntax.Subst`. -/
macro "unfold_reducts" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [
      Feijoa.Syntax.Tm.hcomFast_eq,
      Feijoa.Syntax.comPiReductFast_eq,
      Feijoa.Syntax.comSigmaReductFast_eq,
      Feijoa.Syntax.comPathPReductFast_eq,
      Feijoa.Syntax.fhcomFillFast_eq,
      Feijoa.Syntax.s1RecFhcomReductFast_eq,
      Feijoa.Syntax.suspRecFhcomReductFast_eq,
      Feijoa.Syntax.comSuspReductFast_eq,
      Feijoa.Syntax.coeSuspFhcomReductFast_eq,
      Feijoa.Syntax.truncSqTyFast_eq,
      Feijoa.Syntax.truncRecFhcomReductFast_eq,
      Feijoa.Syntax.comTruncReductFast_eq,
      Feijoa.Syntax.coeTruncFhcomReductFast_eq,
      Feijoa.Syntax.comIdReductFast_eq,
      Feijoa.Syntax.coeIdIdInReductFast_eq,
      Feijoa.Syntax.coeIdFhcomReductFast_eq,
      Feijoa.Syntax.idRecIdInReductFast_eq,
      Feijoa.Syntax.idRecFhcomReductFast_eq,
      Feijoa.Syntax.Tm.reflIdFast_eq,
      Feijoa.Syntax.hfiberFast_eq,
      Feijoa.Syntax.isContrFast_eq,
      Feijoa.Syntax.isEquivTyFast_eq,
      Feijoa.Syntax.equivTyFast_eq,
      Feijoa.Syntax.idEquivFast_eq,
      Feijoa.Syntax.glueToFiberFast_eq,
      Feijoa.Syntax.contrExtendFast_eq,
      Feijoa.Syntax.wglueFast_eq,
      Feijoa.Syntax.icomGlueFast_eq,
      Feijoa.Syntax.comGlueReductFast_eq,
      Feijoa.Syntax.comUReductFast_eq,
      Feijoa.Syntax.quotEqTyFast_eq,
      Feijoa.Syntax.quotSetTyFast_eq,
      Feijoa.Syntax.quotRecTruncReductFast_eq,
      Feijoa.Syntax.quotRecFhcomReductFast_eq,
      Feijoa.Syntax.coeQuotEqRLineFast_eq,
      Feijoa.Syntax.coeQuotEqReductFast_eq,
      Feijoa.Syntax.coeQuotTruncReductFast_eq,
      Feijoa.Syntax.comQuotReductFast_eq,
      Feijoa.Syntax.coeQuotFhcomReductFast_eq,
      Feijoa.Syntax.pushoutRecFhcomReductFast_eq,
      Feijoa.Syntax.coePushoutGlueReductFast_eq,
      Feijoa.Syntax.comPushoutReductFast_eq,
      Feijoa.Syntax.coePushoutFhcomReductFast_eq,
      Feijoa.Syntax.Cof.dshiftFast_eq,
      Feijoa.Syntax.FaceCtx.dshiftFast_eq] $[$loc]?)
