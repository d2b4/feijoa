import Feijoa.Syntax.FastSubst.Defs

/-!
# Zero-Closure HIT & Cubical Reducts (`Feijoa.Syntax.FastSubst.Reducts`, issues #124/#125)

`FastSubst` twins of the `com*Reduct`/`coe*Reduct`/`quot*Reduct`/`*RecFhcomReduct` reducts and
eliminator premise types of `Feijoa.Syntax.Subst`, for the kernel (`Whnf`, `Conv`) and the
extraction reducer. Each twin builds the same term as its declarative counterpart, but through
the defunctionalized `shiftDT`/`tsubstFast`/`dsubstFast` passes instead of the `Fin.cases`-based
`DSub`/`TRen`/`TSub` helpers (`D17`, issue #100). `Feijoa.Syntax.FastSubst.ReductsSound` proves
each twin equal to its counterpart (`*Fast_eq`), so the declarative reducts in `Subst.lean` stay
the specification.
-/

namespace Feijoa.Syntax

/-! ## 1. Derived Cubical Operations -/

def Tm.hcomFast {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) : Tm d n :=
  .com A.dshiftFast r r' φ t b

/-! ## 2. Kan `com` Reducts for `Π`, `Σ`, `PathP` -/

def comPiReductFast {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let back : Tm (d + 1) (n + 1) :=
    Tm.coe A.tshiftFast.dwk1Fast r'.dshiftFast (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) :=
    Tm.coe A.tshiftFast r' r (.var 0)
  let B' : Ty (d + 1) (n + 1) := B.tsubstFast (.replace0 back)
  let tube : Tm (d + 1) (n + 1) := .app t.tshiftFast back
  let cap : Tm d (n + 1) := .app b.tshiftFast backAtR
  .lam (A.dsubst1Fast r') (.com B' r r' φ tube cap)

def comSigmaReductFast {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fstFill : Tm (d + 1) n :=
    .com A.dwk1Fast r.dshiftFast (.var 0) φ.dshiftFast (.fst t.dwk1Fast) (.fst b.dshiftFast)
  let p1 : Tm d n := .com A r r' φ (.fst t) (.fst b)
  let p2 : Tm d n := .com (B.tsubst1Fast fstFill) r r' φ (.snd t) (.snd b)
  .pair p1 p2

def comPathPReductFast {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let φ_ext : Cof (d + 1) := .cor φ.dshiftFast (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
  let tube : Tm (d + 2) n :=
    .split φ.dshiftFast.dshiftFast (.papp t.dwk1Fast (.var 1))
      (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
      (.split (.ceq (.var 1) .zero) a0.dwk1Fast
              (.ceq (.var 1) .one) a1.dwk1Fast)
  let cap : Tm (d + 1) n := .papp b.dshiftFast (.var 0)
  .plam (.com A.dswap01Fast r.dshiftFast r'.dshiftFast φ_ext tube cap)

/-! ## 3. Eliminators on `fhcom` and HIT `com`/`coe` Reducts (`S1`, `Susp`, `Trunc`, `Id`) -/

def fhcomFillFast {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) : Tm (d + 1) n :=
  .fhcom A.dshiftFast r.dshiftFast (.var 0) φ.dshiftFast t.dwk1Fast b.dshiftFast

def s1RecFhcomReductFast {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFillFast .s1 r φ t a
  let C_line : Ty (d + 1) n := C.dshiftFast.tsubst1Fast fill
  let tube : Tm (d + 1) n := .s1Rec C.dshiftFast b.dshiftFast l.dwk1Fast t
  let cap : Tm d n := .s1Rec C b l a
  .com C_line r r' φ tube cap

def suspRecFhcomReductFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFillFast (.susp A) r φ t a
  let C_line : Ty (d + 1) n := C.dshiftFast.tsubst1Fast fill
  let tube : Tm (d + 1) n :=
    .suspRec C.dshiftFast nTerm.dshiftFast sTerm.dshiftFast m.dwk1Fast t
  let cap : Tm d n := .suspRec C nTerm sTerm m a
  .com C_line r r' φ tube cap

def comSuspReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.susp (A.dsubst1Fast r')) r r' φ
    (.coeSusp A.dwk1Fast (.var 0) r'.dshiftFast u)
    (.coeSusp A r r' b)

def coeSuspFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.susp (A.dsubst1Fast r')) s s' ψ
    (.coeSusp A.dwk1Fast r.dshiftFast r'.dshiftFast v)
    (.coeSusp A r r' c)

/-- `truncSqTy` with `C.tren (TRen.lift TRen.shift)` as one `shiftDT` pass at term cut `1` and
    `C↑[squash x y i / z]` as `FastTSub.head`. -/
def truncSqTyFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) : Ty d n :=
  .pi (.trunc A)
    (.pi (.trunc A.tshiftFast)
      (.pi C.tshiftFast
        (.pi (C.shiftDT 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)).tshiftFast
          (.pathP (C.dshiftFast.tsubstFast (.head 3 (.squash (.var 3) (.var 2) (.var 0))))
            (.var 1) (.var 0)))))

def truncRecFhcomReductFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFillFast (.trunc A) r φ t a
  let C_line : Ty (d + 1) n := C.dshiftFast.tsubst1Fast fill
  let tube : Tm (d + 1) n := .truncRec C.dshiftFast f.dshiftFast sq.dshiftFast t
  let cap : Tm d n := .truncRec C f sq a
  .com C_line r r' φ tube cap

def comTruncReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.trunc (A.dsubst1Fast r')) r r' φ
    (.coeTrunc A.dwk1Fast (.var 0) r'.dshiftFast u)
    (.coeTrunc A r r' b)

def coeTruncFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.trunc (A.dsubst1Fast r')) s s' ψ
    (.coeTrunc A.dwk1Fast r.dshiftFast r'.dshiftFast v)
    (.coeTrunc A r r' c)

def comIdReductFast {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.id (A.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r')) r r' φ
    (.coeId A.dwk1Fast a0.dwk1Fast a1.dwk1Fast (.var 0) r'.dshiftFast u)
    (.coeId A a0 a1 r r' b)

def coeIdIdInReductFast {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (p : Tm d n) : Tm d n :=
  .idIn (.cand (.ceq r r') φ)
    (.plam (.com A.dwk1Fast r.dshiftFast r'.dshiftFast
      (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.split (.ceq (.var 1) .zero) a0.dwk1Fast (.ceq (.var 1) .one) a1.dwk1Fast)
      (.papp p.dshiftFast (.var 0))))

def coeIdFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.id (A.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r')) s s' ψ
    (.coeId A.dwk1Fast a0.dwk1Fast a1.dwk1Fast r.dshiftFast r'.dshiftFast v)
    (.coeId A a0 a1 r r' c)

def idRecIdInReductFast {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) : Tm d n :=
  let φ_i : Cof (d + 1) := .cor φ.dshiftFast (.ceq (.var 0) .zero)
  let φ_ij_l : Cof (d + 2) := φ_i.dshiftFast
  let φ_ij_r : Cof (d + 2) := .ceq (.var 1) .one
  let h : Tm (d + 2) n :=
    .com A.dshiftFast.dshiftFast.dshiftFast .zero (.var 0) (.cor φ_ij_l φ_ij_r)
      (.split φ_ij_l.dshiftFast a0.dshiftFast.dshiftFast.dshiftFast φ_ij_r.dshiftFast
        (.papp p.dshiftFast.dshiftFast.dshiftFast (.var 0)))
      a0.dshiftFast.dshiftFast
  let y : Tm (d + 1) n := h.dsubst1Fast .one
  let q : Tm (d + 1) n := .idIn φ_i (.plam h)
  .com (C.dshiftFast.tsubst2Fast y q) .zero .one φ dTerm.dshiftFast dTerm

def idRecFhcomReductFast {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFillFast (.id A a0 a1) r φ t a
  let C_line : Ty (d + 1) n := C.dshiftFast.tsubst2Fast a1.dshiftFast fill
  let tube : Tm (d + 1) n := .idRec A.dshiftFast a0.dshiftFast C.dshiftFast dTerm.dshiftFast t
  let cap : Tm d n := .idRec A a0 C dTerm a
  .com C_line r r' φ tube cap

/-- `Tm.reflId` with the dimension shift done by `dshiftFast`. -/
def Tm.reflIdFast {d n : Nat} (a : Tm d n) : Tm d n :=
  .idIn .ctop (.plam a.dshiftFast)

/-! ## 4. Equivalences and the `Glue`/`U l` Reducts -/

def hfiberFast {d n : Nat} (A B : Ty d n) (fn b : Tm d n) : Ty d n :=
  .sigma A (.pathP B.dshiftFast.tshiftFast (.app fn.tshiftFast (.var 0)) b.tshiftFast)

def isContrFast {d n : Nat} (C : Ty d n) : Ty d n :=
  .sigma C (.pi C.tshiftFast (.pathP C.dshiftFast.tshiftFast.tshiftFast (.var 1) (.var 0)))

def isEquivTyFast {d n : Nat} (A B : Ty d n) (fn : Tm d n) : Ty d n :=
  .pi B (isContrFast (hfiberFast A.tshiftFast B.tshiftFast fn.tshiftFast (.var 0)))

def equivTyFast {d n : Nat} (A B : Ty d n) : Ty d n :=
  .sigma (.pi A B.tshiftFast) (isEquivTyFast A.tshiftFast B.tshiftFast (.var 0))

def idEquivFast {d n : Nat} (A : Ty d n) : Tm d n :=
  let idFn : Tm d n := .lam A (.var 0)
  let fib : Ty d (n + 1) := hfiberFast A.tshiftFast A.tshiftFast idFn.tshiftFast (.var 0)
  let A2 : Ty d (n + 2) := A.tshiftFast.tshiftFast
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) (Tm.var 1).dshiftFast.dshiftFast
           (.ceq (.var 1) .one) (.papp (Tm.snd (.var 0)).dshiftFast.dshiftFast (.var 0))
  let xLine : Tm (d + 1) (n + 2) :=
    Tm.hcomFast A2.dshiftFast .one .zero φi tubeX (Tm.var 1).dshiftFast
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) (Tm.var 1).dshiftFast.dshiftFast.dshiftFast
           (.ceq (.var 2) .one) (.papp (Tm.snd (.var 0)).dshiftFast.dshiftFast.dshiftFast (.var 0))
  let qSq : Tm (d + 2) (n + 2) :=
    Tm.hcomFast A2.dshiftFast.dshiftFast .one (.var 0) φi.dshiftFast tubeQ
      (Tm.var 1).dshiftFast.dshiftFast
  .pair idFn
    (.lam A
      (.pair (.pair (.var 0) (.plam (Tm.var 0).dshiftFast))
        (.lam fib (.plam (.pair xLine (.plam qSq))))))

def glueToFiberFast {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n :=
  .pair g (.plam (Tm.unglue α f B g).dshiftFast)

def contrExtendFast {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    Tm d n :=
  .com A.dshiftFast .zero .one β (.papp (.app (Tm.snd contr).dshiftFast x.dshiftFast) (.var 0))
    (.fst contr)

def wglueFast {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) : Tm d n :=
  .glueTm α T f B (.fst h)
    (.com B.dshiftFast .one .zero (.cor α β)
      (.split α.dshiftFast (.papp (Tm.snd h).dshiftFast (.var 0)) β.dshiftFast
        (Tm.unglue α f B g).dshiftFast)
      b)

def icomGlueFast {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let α' := α.dsubst1Fast r'
  let T' := T.dsubst1Fast r'
  let f' := f.dsubst1Fast r'
  let B' := B.dsubst1Fast r'
  let b' := .com B r r' c (.unglue α f B t)
    (.unglue (α.dsubst1Fast r) (f.dsubst1Fast r) (B.dsubst1Fast r) b)
  let δ := .cor c (.ceq r r')
  let g := .split c (t.dsubst1Fast r') (.ceq r r') b
  let Afib := hfiberFast T' B' (.fst f') b'
  wglueFast α' T' f' B' (contrExtendFast Afib (.app (.snd f') b') δ (glueToFiberFast α' f' B' g))
    b' δ g

def comGlueReductFast {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let fillT := .com T.dwk1Fast r.dshiftFast (.var 0) c.dshiftFast t.dwk1Fast b.dshiftFast
  icomGlueFast α T f B r r' (.cor c (.call α))
    (.split c.dshiftFast t (Cof.call α).dshiftFast fillT) b

def comUReductFast {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Tm d n :=
  let A_line : Ty (d + 1) n := .el t
  let A_r' : Ty d n := .el (t.dsubst1Fast r')
  let f_j : Tm (d + 1) n :=
    .lam A_r'.dshiftFast (Tm.coe A_line.tshiftFast.dwk1Fast r'.dshiftFast (.var 0) (.var 0))
  let f_r : Tm d n :=
    .lam A_r' (Tm.coe A_line.tshiftFast r' r (.var 0))
  let E_line : Ty (d + 1) n := isEquivTyFast A_r'.dshiftFast A_line f_j
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd (idEquivFast A_r')))
  .cGlue (.cor α (.ceq r r'))
    (.split α (t.dsubst1Fast r') (.ceq r r') b)
    (.split α e_α (.ceq r r') (idEquivFast (.el b)))
    b

/-! ## 5. Set Quotient (`Quot A R`) Premise Types and Reducts -/

def quotEqTyFast {d n : Nat} (A : Ty d n) (R : Ty d (n + 2))
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) : Ty d n :=
  .pi A (.pi A.tshiftFast (.pi R
    (.pathP (C.dshiftFast.tsubstFast (.head 2 (.quotEq (.var 2) (.var 1) (.var 0) (.var 0))))
      (f.tsubstFast (.head 2 (.var 2))) (f.tsubstFast (.head 2 (.var 1))))))

def quotSetTyFast {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) : Ty d n :=
  let Q : Ty d n := .quot A R
  .pi Q
    (.pi Q.tshiftFast
      (.pi (.pathP (Q.dshiftFast.shiftDT 0 0 (Nat.le_refl _) 0 2 (Nat.le_refl _)) (.var 1) (.var 0))
        (.pi (.pathP (Q.dshiftFast.shiftDT 0 0 (Nat.le_refl _) 0 3 (Nat.le_refl _)) (.var 2) (.var 1))
          (.pi (C.tsubstFast (.head 3 (.var 3)))
            (.pi (C.tsubstFast (.head 4 (.var 3)))
              (.pi (.pathP (C.dshiftFast.tsubstFast (.head 5 (.papp (.var 3) (.var 0)))) (.var 1) (.var 0))
                (.pi (.pathP (C.dshiftFast.tsubstFast (.head 6 (.papp (.var 3) (.var 0)))) (.var 2) (.var 1))
                  (.pathP
                    (.pathP (C.dshiftFast.dshiftFast.tsubstFast
                      (.head 7 (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0))))
                      (.var 3) (.var 2))
                    (.var 1) (.var 0)))))))))

def quotRecTruncReductFast {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (eq tr x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  let rx := Tm.quotRec C f eq tr x
  let ry := Tm.quotRec C f eq tr y
  let rp := Tm.plam (.quotRec C.dshiftFast f.dshiftFast eq.dshiftFast tr.dshiftFast
    (.papp p.dshiftFast (.var 0)))
  let rq := Tm.plam (.quotRec C.dshiftFast f.dshiftFast eq.dshiftFast tr.dshiftFast
    (.papp q.dshiftFast (.var 0)))
  .papp (.papp (.app (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp) rq) r) s

def quotRecFhcomReductFast {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFillFast (.quot A R) r φ t a
  let C_line : Ty (d + 1) n := C.dshiftFast.tsubst1Fast fill
  let tube : Tm (d + 1) n :=
    .quotRec C.dshiftFast f.dshiftFast eq.dshiftFast tr.dshiftFast t
  let cap : Tm d n := .quotRec C f eq tr a
  .com C_line r r' φ tube cap

def coeQuotEqRLineFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r : Dim d) (a0 a1 : Tm d n) : Ty (d + 1) n :=
  let a0Line := Tm.coe A.dwk1Fast r.dshiftFast (.var 0) a0.dshiftFast
  let a1Line := Tm.coe A.dwk1Fast r.dshiftFast (.var 0) a1.dshiftFast
  R.tsubst2Fast a0Line a1Line

def coeQuotEqReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) : Tm d n :=
  .quotEq (Tm.coe A r r' a0) (Tm.coe A r r' a1)
    (Tm.coe (coeQuotEqRLineFast A R r a0 a1) r r' rel) s

def coeQuotTruncReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  let x' := Tm.coeQuot A R t0 t1 x
  let y' := Tm.coeQuot A R t0 t1 y
  let p' := Tm.plam (.coeQuot A.dwk1Fast R.dwk1Fast t0.dshiftFast t1.dshiftFast
    (.papp p.dshiftFast (.var 0)))
  let q' := Tm.plam (.coeQuot A.dwk1Fast R.dwk1Fast t0.dshiftFast t1.dshiftFast
    (.papp q.dshiftFast (.var 0)))
  .quotTrunc x' y' p' q' r s

def comQuotReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.quot (A.dsubst1Fast r') (R.dsubst1Fast r')) r r' φ
    (.coeQuot A.dwk1Fast R.dwk1Fast (.var 0) r'.dshiftFast u)
    (.coeQuot A R r r' b)

def coeQuotFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.quot (A.dsubst1Fast r') (R.dsubst1Fast r')) s s' ψ
    (.coeQuot A.dwk1Fast R.dwk1Fast r.dshiftFast r'.dshiftFast v)
    (.coeQuot A R r r' c)

/-! ## 6. Homotopy Pushout Reducts -/

def pushoutRecFhcomReductFast {d n : Nat} (A B C : Ty d n) (f g : Tm d n)
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill : Tm (d + 1) n := fhcomFillFast (.pushout A B C f g) r φ t a
  let M_line : Ty (d + 1) n := M.dshiftFast.tsubst1Fast fill
  let tube : Tm (d + 1) n := .pushoutRec M.dshiftFast fl.dshiftFast fr.dshiftFast fg.dwk1Fast t
  let cap : Tm d n := .pushoutRec M fl fr fg a
  .com M_line r r' φ tube cap

def coePushoutGlueReductFast {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (c : Tm d n) (s : Dim d) : Tm d n :=
  let P' : Ty d n :=
    .pushout (A.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r') (f.dsubst1Fast r')
      (g.dsubst1Fast r')
  let cFill : Tm (d + 1) n := Tm.coe C.dwk1Fast r.dshiftFast (.var 0) c.dshiftFast
  let lBranch : Tm (d + 1) n :=
    .inlP (Tm.coe A.dwk1Fast (.var 0) r'.dshiftFast (.app f cFill))
  let rBranch : Tm (d + 1) n :=
    .inrP (Tm.coe B.dwk1Fast (.var 0) r'.dshiftFast (.app g cFill))
  let tube : Tm (d + 1) n :=
    .split (.ceq s.dshiftFast .zero) lBranch (.ceq s.dshiftFast .one) rBranch
  let cap : Tm d n := .glueP (f.dsubst1Fast r') (g.dsubst1Fast r') (Tm.coe C r r' c) s
  .fhcom P' r' r (.cor (.ceq s .zero) (.ceq s .one)) tube cap

def comPushoutReductFast {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  .fhcom (.pushout (A.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r') (f.dsubst1Fast r')
      (g.dsubst1Fast r')) r r' φ
    (.coePushout A.dwk1Fast B.dwk1Fast C.dwk1Fast f.dwk1Fast g.dwk1Fast (.var 0) r'.dshiftFast u)
    (.coePushout A B C f g r r' b)

def coePushoutFhcomReductFast {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  .fhcom (.pushout (A.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r') (f.dsubst1Fast r')
      (g.dsubst1Fast r')) s s' ψ
    (.coePushout A.dwk1Fast B.dwk1Fast C.dwk1Fast f.dwk1Fast g.dwk1Fast r.dshiftFast
      r'.dshiftFast v)
    (.coePushout A B C f g r r' c)

end Feijoa.Syntax
