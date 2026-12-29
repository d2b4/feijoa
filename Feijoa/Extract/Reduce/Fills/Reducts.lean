import Feijoa.Extract.Reduce.Fills.Subst

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## `TmFills` for the terms that the reduction rules build (`*Reduct`)

The tube of a composition on `φ` may differ wherever `φ` cannot hold, so its hypothesis has
`D ∨ DeadFace φ` where the others have `D`. -/

private theorem TyFills.replace0 {D : Prop} {d n : Nat} {A A' : Ty d (n + 1)}
    {u u' : Tm d (n + 1)} (h : TyFills D A A') (hu : TmFills D u u') :
    TyFills D (A.tsubst (TSub.replace0 u)) (A'.tsubst (TSub.replace0 u')) := h.tsubst (.replace0 hu)

/-- Closes `D ∨ DeadFace φ → D'`, where `D'` has more alternatives, or faces that imply `φ`. -/
local macro "fills_prop" : tactic => `(tactic|
  first
  | exact fun h => h
  | (intro h
     first
     | (cases h <;> solve_by_elim (maxDepth := 8) [Or.inl, Or.inr, DeadFace.dsubst])
     | solve_by_elim (maxDepth := 8) [Or.inl, Or.inr, DeadFace.dsubst]))

/-- Proves `TmFills` or `TyFills` for a term built from the terms in the hypotheses. -/
local macro "fills" : tactic => `(tactic|
  repeat' first
    | exact .refl _
    | (refine TmFills.mono (by assumption) ?_; fills_prop; done)
    | (refine TyFills.mono (by assumption) ?_; fills_prop; done)
    | (refine TmFills.dsubst' (by assumption) _ ?_; fills_prop; done)
    | (refine TyFills.dsubst' (by assumption) _ ?_; fills_prop; done)
    | apply TmFills.dsubst
    | apply TyFills.dsubst
    | apply TmFills.tren
    | apply TyFills.tren
    | apply TyFills.tsubst1
    | apply TyFills.tsubst2
    | apply TyFills.replace0
    | apply TmFills.coe
    | apply TyFills.hfiber
    | apply TmFills.fhcomFill
    | constructor)

theorem TmFills.coe {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {r r' : Dim d} {b b' : Tm d n} (hA : TyFills D A A')
    (hb : TmFills D b b') :
    TmFills D (Tm.coe A r r' b) (Tm.coe A' r r' b') := by
  unfold Tm.coe; fills

theorem TyFills.hfiber {D : Prop} {d n : Nat}
    {A A' B B' : Ty d n} {fn fn' b b' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (hfn : TmFills D fn fn') (hb : TmFills D b b') :
    TyFills D (hfiber A B fn b) (hfiber A' B' fn' b') := by
  unfold Syntax.hfiber; fills

theorem TyFills.isContr {D : Prop} {d n : Nat}
    {C C' : Ty d n} (hC : TyFills D C C') :
    TyFills D (isContr C) (isContr C') := by
  unfold Syntax.isContr; fills

theorem TyFills.isEquivTy {D : Prop} {d n : Nat}
    {A A' B B' : Ty d n} {fn fn' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (hfn : TmFills D fn fn') :
    TyFills D (isEquivTy A B fn) (isEquivTy A' B' fn') := by
  unfold Syntax.isEquivTy; fills

theorem TmFills.idEquiv {D : Prop} {d n : Nat}
    {A A' : Ty d n} (hA : TyFills D A A') :
    TmFills D (idEquiv A) (idEquiv A') := by
  unfold Syntax.idEquiv; fills

theorem TmFills.glueToFiber {D : Prop} {d n : Nat}
    {α : Cof d} {f f' : Tm d n} {B B' : Ty d n} {g g' : Tm d n} (hf : TmFills D f f')
    (hB : TyFills D B B') (hg : TmFills D g g') :
    TmFills D (glueToFiber α f B g) (glueToFiber α f' B' g') := by
  unfold Syntax.glueToFiber; fills

theorem TmFills.contrExtend {D : Prop} {d n : Nat}
    {A A' : Ty d n} {contr contr' : Tm d n} {β : Cof d} {x x' : Tm d n} (hA : TyFills D A A')
    (hcontr : TmFills D contr contr') (hx : TmFills D x x') :
    TmFills D (contrExtend A contr β x) (contrExtend A' contr' β x') := by
  unfold Syntax.contrExtend; fills

theorem TmFills.fhcomFill {D : Prop} {d n : Nat}
    {A A' : Ty d n} {r : Dim d} {φ : Cof d} {t t' : Tm (d + 1) n} {b b' : Tm d n}
    (hA : TyFills D A A') (ht : TmFills (D ∨ DeadFace φ) t t') (hb : TmFills D b b') :
    TmFills D (fhcomFill A r φ t b) (fhcomFill A' r φ t' b') := by
  unfold Syntax.fhcomFill; fills

theorem TyFills.coeQuotEqRLine {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)} {r : Dim d} {a0 a0' a1 a1' : Tm d n}
    (hA : TyFills D A A') (hR : TyFills D R R') (ha0 : TmFills D a0 a0') (ha1 : TmFills D a1 a1') :
    TyFills D (coeQuotEqRLine A R r a0 a1) (coeQuotEqRLine A' R' r a0' a1') := by
  unfold Syntax.coeQuotEqRLine; fills

theorem TmFills.wglue {D : Prop} {d n : Nat}
    {α : Cof d} {T T' : Ty d n} {f f' : Tm d n} {B B' : Ty d n} {h h' b b' : Tm d n} {β : Cof d}
    {g g' : Tm d n} (hT : TyFills D T T') (hf : TmFills D f f') (hB : TyFills D B B')
    (hh : TmFills D h h') (hb : TmFills D b b') (hg : TmFills D g g') :
    TmFills D (wglue α T f B h b β g) (wglue α T' f' B' h' b' β g') := by
  unfold Syntax.wglue; fills

theorem TmFills.icomGlue {D : Prop} {d n : Nat}
    {α : Cof (d + 1)} {T T' : Ty (d + 1) n} {f f' : Tm (d + 1) n} {B B' : Ty (d + 1) n}
    {r r' : Dim d} {c : Cof d} {t t' : Tm (d + 1) n} {b b' : Tm d n} (hT : TyFills D T T')
    (hf : TmFills D f f') (hB : TyFills D B B') (ht : TmFills (D ∨ DeadFace c) t t')
    (hb : TmFills D b b') :
    TmFills D (icomGlue α T f B r r' c t b) (icomGlue α T' f' B' r r' c t' b') := by
  unfold Syntax.icomGlue; fills

theorem TmFills.comGlueReduct {D : Prop} {d n : Nat}
    {α : Cof (d + 1)} {T T' : Ty (d + 1) n} {f f' : Tm (d + 1) n} {B B' : Ty (d + 1) n}
    {r r' : Dim d} {c : Cof d} {t t' : Tm (d + 1) n} {b b' : Tm d n} (hT : TyFills D T T')
    (hf : TmFills D f f') (hB : TyFills D B B') (ht : TmFills (D ∨ DeadFace c) t t')
    (hb : TmFills D b b') :
    TmFills D (comGlueReduct α T f B r r' c t b) (comGlueReduct α T' f' B' r r' c t' b') := by
  unfold Syntax.comGlueReduct; fills

theorem TmFills.comUReduct {D : Prop} {d n : Nat}
    {r r' : Dim d} {α : Cof d} {t t' : Tm (d + 1) n} {b b' : Tm d n}
    (ht : TmFills (D ∨ DeadFace α) t t') (hb : TmFills D b b') :
    TmFills D (comUReduct r r' α t b) (comUReduct r r' α t' b') := by
  unfold Syntax.comUReduct; fills

theorem TmFills.comPiReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {B B' : Ty (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t t' : Tm (d + 1) n} {b b' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (ht : TmFills (D ∨ DeadFace φ) t t') (hb : TmFills D b b') :
    TmFills D (comPiReduct A B r r' φ t b) (comPiReduct A' B' r r' φ t' b') := by
  unfold Syntax.comPiReduct; fills

theorem TmFills.comSigmaReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {B B' : Ty (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t t' : Tm (d + 1) n} {b b' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (ht : TmFills (D ∨ DeadFace φ) t t') (hb : TmFills D b b') :
    TmFills D (comSigmaReduct A B r r' φ t b) (comSigmaReduct A' B' r r' φ t' b') := by
  unfold Syntax.comSigmaReduct; fills

theorem TmFills.s1RecFhcomReduct {D : Prop} {d n : Nat}
    {C C' : Ty d (n + 1)} {b b' : Tm d n} {l l' : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {t t' : Tm (d + 1) n} {a a' : Tm d n} (hC : TyFills D C C') (hb : TmFills D b b')
    (hl : TmFills D l l') (ht : TmFills (D ∨ DeadFace φ) t t') (ha : TmFills D a a') :
    TmFills D (s1RecFhcomReduct C b l r r' φ t a) (s1RecFhcomReduct C' b' l' r r' φ t' a') := by
  unfold Syntax.s1RecFhcomReduct; fills

theorem TmFills.suspRecFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty d n} {C C' : Ty d (n + 1)} {nTerm nTerm' sTerm sTerm' : Tm d n}
    {m m' : Tm (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d} {t t' : Tm (d + 1) n} {a a' : Tm d n}
    (hA : TyFills D A A') (hC : TyFills D C C') (hnTerm : TmFills D nTerm nTerm')
    (hsTerm : TmFills D sTerm sTerm') (hm : TmFills D m m') (ht : TmFills (D ∨ DeadFace φ) t t')
    (ha : TmFills D a a') :
    TmFills D (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a)
      (suspRecFhcomReduct A' C' nTerm' sTerm' m' r r' φ t' a') := by
  unfold Syntax.suspRecFhcomReduct; fills

theorem TmFills.comSuspReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u u' : Tm (d + 1) n} {b b' : Tm d n}
    (hA : TyFills D A A') (hu : TmFills (D ∨ DeadFace φ) u u') (hb : TmFills D b b') :
    TmFills D (comSuspReduct A r r' φ u b) (comSuspReduct A' r r' φ u' b') := by
  unfold Syntax.comSuspReduct; fills

theorem TmFills.coeSuspFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v v' : Tm (d + 1) n} {c c' : Tm d n}
    (hA : TyFills D A A') (hv : TmFills (D ∨ DeadFace ψ) v v') (hc : TmFills D c c') :
    TmFills D (coeSuspFhcomReduct A r r' s s' ψ v c) (coeSuspFhcomReduct A' r r' s s' ψ v' c') := by
  unfold Syntax.coeSuspFhcomReduct; fills

theorem TmFills.truncRecSquashReduct {D : Prop} {d n : Nat}
    {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {sq sq' x x' y y' : Tm d n} {r : Dim d}
    (hC : TyFills D C C') (hf : TmFills D f f') (hsq : TmFills D sq sq') (hx : TmFills D x x')
    (hy : TmFills D y y') :
    TmFills D (truncRecSquashReduct C f sq x y r) (truncRecSquashReduct C' f' sq' x' y' r) := by
  unfold Syntax.truncRecSquashReduct; fills

theorem TmFills.truncRecFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty d n} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {sq sq' : Tm d n} {r r' : Dim d}
    {φ : Cof d} {t t' : Tm (d + 1) n} {a a' : Tm d n} (hA : TyFills D A A') (hC : TyFills D C C')
    (hf : TmFills D f f') (hsq : TmFills D sq sq') (ht : TmFills (D ∨ DeadFace φ) t t')
    (ha : TmFills D a a') :
    TmFills D (truncRecFhcomReduct A C f sq r r' φ t a)
      (truncRecFhcomReduct A' C' f' sq' r r' φ t' a') := by
  unfold Syntax.truncRecFhcomReduct; fills

theorem TmFills.comTruncReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u u' : Tm (d + 1) n} {b b' : Tm d n}
    (hA : TyFills D A A') (hu : TmFills (D ∨ DeadFace φ) u u') (hb : TmFills D b b') :
    TmFills D (comTruncReduct A r r' φ u b) (comTruncReduct A' r r' φ u' b') := by
  unfold Syntax.comTruncReduct; fills

theorem TmFills.coeTruncFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d} {v v' : Tm (d + 1) n} {c c' : Tm d n}
    (hA : TyFills D A A') (hv : TmFills (D ∨ DeadFace ψ) v v') (hc : TmFills D c c') :
    TmFills D (coeTruncFhcomReduct A r r' s s' ψ v c) (coeTruncFhcomReduct A' r r' s s' ψ v' c') := by
  unfold Syntax.coeTruncFhcomReduct; fills

theorem TmFills.comIdReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {u u' : Tm (d + 1) n} {b b' : Tm d n} (hA : TyFills D A A') (ha0 : TmFills D a0 a0')
    (ha1 : TmFills D a1 a1') (hu : TmFills (D ∨ DeadFace φ) u u') (hb : TmFills D b b') :
    TmFills D (comIdReduct A a0 a1 r r' φ u b) (comIdReduct A' a0' a1' r r' φ u' b') := by
  unfold Syntax.comIdReduct; fills

theorem TmFills.coeIdIdInReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {p p' : Tm d n} (hA : TyFills D A A') (ha0 : TmFills D a0 a0') (ha1 : TmFills D a1 a1')
    (hp : TmFills D p p') :
    TmFills D (coeIdIdInReduct A a0 a1 r r' φ p) (coeIdIdInReduct A' a0' a1' r r' φ p') := by
  unfold Syntax.coeIdIdInReduct; fills

theorem TmFills.coeIdFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
    {v v' : Tm (d + 1) n} {c c' : Tm d n} (hA : TyFills D A A') (ha0 : TmFills D a0 a0')
    (ha1 : TmFills D a1 a1') (hv : TmFills (D ∨ DeadFace ψ) v v') (hc : TmFills D c c') :
    TmFills D (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
      (coeIdFhcomReduct A' a0' a1' r r' s s' ψ v' c') := by
  unfold Syntax.coeIdFhcomReduct; fills

theorem TmFills.idRecIdInReduct {D : Prop} {d n : Nat}
    {A A' : Ty d n} {a0 a0' : Tm d n} {C C' : Ty d (n + 2)} {dTerm dTerm' : Tm d n} {φ : Cof d}
    {p p' : Tm d n} (hA : TyFills D A A') (ha0 : TmFills D a0 a0') (hC : TyFills D C C')
    (hdTerm : TmFills D dTerm dTerm') (hp : TmFills D p p') :
    TmFills D (idRecIdInReduct A a0 C dTerm φ p) (idRecIdInReduct A' a0' C' dTerm' φ p') := by
  unfold Syntax.idRecIdInReduct; fills

theorem TmFills.idRecFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty d n} {a0 a0' a1 a1' : Tm d n} {C C' : Ty d (n + 2)} {dTerm dTerm' : Tm d n}
    {r r' : Dim d} {φ : Cof d} {t t' : Tm (d + 1) n} {a a' : Tm d n} (hA : TyFills D A A')
    (ha0 : TmFills D a0 a0') (ha1 : TmFills D a1 a1') (hC : TyFills D C C')
    (hdTerm : TmFills D dTerm dTerm') (ht : TmFills (D ∨ DeadFace φ) t t') (ha : TmFills D a a') :
    TmFills D (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a)
      (idRecFhcomReduct A' a0' a1' C' dTerm' r r' φ t' a') := by
  unfold Syntax.idRecFhcomReduct; fills

theorem TmFills.quotRecEqReduct {D : Prop} {d n : Nat}
    {eq eq' a0 a0' a1 a1' rel rel' : Tm d n} {r : Dim d} (heq : TmFills D eq eq')
    (ha0 : TmFills D a0 a0') (ha1 : TmFills D a1 a1') (hrel : TmFills D rel rel') :
    TmFills D (quotRecEqReduct eq a0 a1 rel r) (quotRecEqReduct eq' a0' a1' rel' r) := by
  unfold Syntax.quotRecEqReduct; fills

theorem TmFills.quotRecTruncReduct {D : Prop} {d n : Nat}
    {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {eq eq' tr tr' x x' y y' p p' q q' : Tm d n}
    {r s : Dim d} (hC : TyFills D C C') (hf : TmFills D f f') (heq : TmFills D eq eq')
    (htr : TmFills D tr tr') (hx : TmFills D x x') (hy : TmFills D y y') (hp : TmFills D p p')
    (hq : TmFills D q q') :
    TmFills D (quotRecTruncReduct C f eq tr x y p q r s)
      (quotRecTruncReduct C' f' eq' tr' x' y' p' q' r s) := by
  unfold Syntax.quotRecTruncReduct; fills

theorem TmFills.quotRecFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty d n} {R R' : Ty d (n + 2)} {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)}
    {eq eq' tr tr' : Tm d n} {r r' : Dim d} {φ : Cof d} {t t' : Tm (d + 1) n} {a a' : Tm d n}
    (hA : TyFills D A A') (hR : TyFills D R R') (hC : TyFills D C C') (hf : TmFills D f f')
    (heq : TmFills D eq eq') (htr : TmFills D tr tr') (ht : TmFills (D ∨ DeadFace φ) t t')
    (ha : TmFills D a a') :
    TmFills D (quotRecFhcomReduct A R C f eq tr r r' φ t a)
      (quotRecFhcomReduct A' R' C' f' eq' tr' r r' φ t' a') := by
  unfold Syntax.quotRecFhcomReduct; fills

theorem TmFills.coeQuotEqReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)} {r r' : Dim d}
    {a0 a0' a1 a1' rel rel' : Tm d n} {s : Dim d} (hA : TyFills D A A') (hR : TyFills D R R')
    (ha0 : TmFills D a0 a0') (ha1 : TmFills D a1 a1') (hrel : TmFills D rel rel') :
    TmFills D (coeQuotEqReduct A R r r' a0 a1 rel s) (coeQuotEqReduct A' R' r r' a0' a1' rel' s) := by
  unfold Syntax.coeQuotEqReduct; fills

theorem TmFills.coeQuotTruncReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)} {t0 t1 : Dim d}
    {x x' y y' p p' q q' : Tm d n} {r s : Dim d} (hA : TyFills D A A') (hR : TyFills D R R')
    (hx : TmFills D x x') (hy : TmFills D y y') (hp : TmFills D p p') (hq : TmFills D q q') :
    TmFills D (coeQuotTruncReduct A R t0 t1 x y p q r s)
      (coeQuotTruncReduct A' R' t0 t1 x' y' p' q' r s) := by
  unfold Syntax.coeQuotTruncReduct; fills

theorem TmFills.comQuotReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)} {r r' : Dim d} {φ : Cof d}
    {u u' : Tm (d + 1) n} {b b' : Tm d n} (hA : TyFills D A A') (hR : TyFills D R R')
    (hu : TmFills (D ∨ DeadFace φ) u u') (hb : TmFills D b b') :
    TmFills D (comQuotReduct A R r r' φ u b) (comQuotReduct A' R' r r' φ u' b') := by
  unfold Syntax.comQuotReduct; fills

theorem TmFills.coeQuotFhcomReduct {D : Prop} {d n : Nat}
    {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)} {r r' s s' : Dim d} {ψ : Cof d}
    {v v' : Tm (d + 1) n} {c c' : Tm d n} (hA : TyFills D A A') (hR : TyFills D R R')
    (hv : TmFills (D ∨ DeadFace ψ) v v') (hc : TmFills D c c') :
    TmFills D (coeQuotFhcomReduct A R r r' s s' ψ v c)
      (coeQuotFhcomReduct A' R' r r' s s' ψ v' c') := by
  unfold Syntax.coeQuotFhcomReduct; fills

theorem TmFills.pushoutRecFhcomReduct {D : Prop} {d n : Nat}
    {A A' B B' C C' : Ty d n} {f f' g g' : Tm d n} {M M' : Ty d (n + 1)}
    {fl fl' fr fr' : Tm d (n + 1)} {fg fg' : Tm (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t t' : Tm (d + 1) n} {a a' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (hC : TyFills D C C') (hf : TmFills D f f') (hg : TmFills D g g') (hM : TyFills D M M')
    (hfl : TmFills D fl fl') (hfr : TmFills D fr fr') (hfg : TmFills D fg fg')
    (ht : TmFills (D ∨ DeadFace φ) t t') (ha : TmFills D a a') :
    TmFills D (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a)
      (pushoutRecFhcomReduct A' B' C' f' g' M' fl' fr' fg' r r' φ t' a') := by
  unfold Syntax.pushoutRecFhcomReduct; fills

theorem TmFills.coePushoutGlueReduct {D : Prop} {d n : Nat}
    {A A' B B' C C' : Ty (d + 1) n} {f f' g g' : Tm (d + 1) n} {r r' : Dim d} {c c' : Tm d n}
    {s : Dim d} (hA : TyFills D A A') (hB : TyFills D B B') (hC : TyFills D C C')
    (hf : TmFills D f f') (hg : TmFills D g g') (hc : TmFills D c c') :
    TmFills D (coePushoutGlueReduct A B C f g r r' c s)
      (coePushoutGlueReduct A' B' C' f' g' r r' c' s) := by
  unfold Syntax.coePushoutGlueReduct; fills

theorem TmFills.comPushoutReduct {D : Prop} {d n : Nat}
    {A A' B B' C C' : Ty (d + 1) n} {f f' g g' : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
    {u u' : Tm (d + 1) n} {b b' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (hC : TyFills D C C') (hf : TmFills D f f') (hg : TmFills D g g')
    (hu : TmFills (D ∨ DeadFace φ) u u') (hb : TmFills D b b') :
    TmFills D (comPushoutReduct A B C f g r r' φ u b)
      (comPushoutReduct A' B' C' f' g' r r' φ u' b') := by
  unfold Syntax.comPushoutReduct; fills

theorem TmFills.coePushoutFhcomReduct {D : Prop} {d n : Nat}
    {A A' B B' C C' : Ty (d + 1) n} {f f' g g' : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
    {v v' : Tm (d + 1) n} {c c' : Tm d n} (hA : TyFills D A A') (hB : TyFills D B B')
    (hC : TyFills D C C') (hf : TmFills D f f') (hg : TmFills D g g')
    (hv : TmFills (D ∨ DeadFace ψ) v v') (hc : TmFills D c c') :
    TmFills D (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
      (coePushoutFhcomReduct A' B' C' f' g' r r' s s' ψ v' c') := by
  unfold Syntax.coePushoutFhcomReduct; fills

end Feijoa.Extract
