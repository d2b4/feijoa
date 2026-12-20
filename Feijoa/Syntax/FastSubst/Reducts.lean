module

public import Feijoa.Syntax.FastSubst.Defs

@[expose] public section

/-!
# Zero-Closure HIT & Cubical Reducts (`Feijoa.Syntax.FastSubst.Reducts`, issues #124/#125)

`FastSubst` twins of the `com*Reduct`/`coe*Reduct`/`quot*Reduct`/`*RecFhcomReduct` reducts and
eliminator premise types of `Feijoa.Syntax.Subst`, for the kernel (`Whnf`, `Conv`) and the
extraction reducer. Each twin builds the same term as its declarative counterpart, but through
the defunctionalized `shiftDT`/`tsubstFast`/`dsubstFast` passes instead of the `Fin.cases`-based
`DSub`/`TRen`/`TSub` helpers (`D17`, issue #100).

Each is plain code: a pass whose result is used twice is bound once with `let` and so runs once.
`Feijoa.Syntax.FastSubst.ReductsSound` proves each twin equal to its counterpart (`*Fast_eq`), so
the declarative reducts in `Subst.lean` stay the specification.
-/

namespace Feijoa.Syntax

/-! ## 1. Derived Cubical Operations -/

def Tm.hcomFast {d n : Nat} (A : Ty d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A1 := A.dshiftFast
  (.com A1 r r' φ t b)

/-! ## 2. Kan `com` Reducts for `Π`, `Σ`, `PathP` -/

def comPiReductFast {d n : Nat}
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A1 := A.tshiftFast
  let A1w := A1.dsubstFast .wk1
  let back : Tm (d + 1) (n + 1) := Tm.coe A1w r'.dshiftFast (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) := Tm.coe A1 r' r (.var 0)
  let B' := B.tsubstFast (.replace0 back)
  let t1 := t.tshiftFast
  let b1 := b.tshiftFast
  let A' := A.dsubstFast (.single r')
  (.lam A' (.com B' r r' φ (.app t1 back) (.app b1 backAtR)))

def comSigmaReductFast {d n : Nat}
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let Aw := A.dsubstFast .wk1
  let φ1 := φ.dshiftFast
  let tw := t.dsubstFast .wk1
  let b1 := b.dshiftFast
  let fstFill : Tm (d + 1) n := .com Aw r.dshiftFast (.var 0) φ1 (.fst tw) (.fst b1)
  let B' := B.tsubstFast (.single fstFill)
  (.pair (.com A r r' φ (.fst t) (.fst b)) (.com B' r r' φ (.snd t) (.snd b)))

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

def fhcomFillFast {d n : Nat}
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm (d + 1) n :=
  let A1 := A.dshiftFast
  let φ1 := φ.dshiftFast
  let tw := t.dsubstFast .wk1
  let b1 := b.dshiftFast
  (.fhcom A1 r.dshiftFast (.var 0) φ1 tw b1)

/-- `C.dshiftFast` is computed once and used twice. -/
def s1RecFhcomReductFast {d n : Nat}
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill := fhcomFillFast .s1 r φ t a
  let C1 := C.dshiftFast
  let Cline := C1.tsubstFast (.single fill)
  let b1 := b.dshiftFast
  let lw := l.dsubstFast .wk1
  (.com Cline r r' φ (.s1Rec C1 b1 lw t) (.s1Rec C b l a))

def suspRecFhcomReductFast {d n : Nat}
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m0 : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill := fhcomFillFast (.susp A) r φ t a
  let C1 := C.dshiftFast
  let Cline := C1.tsubstFast (.single fill)
  let n1 := nTerm.dshiftFast
  let s1 := sTerm.dshiftFast
  let mw := m0.dsubstFast .wk1
  (.com Cline r r' φ (.suspRec C1 n1 s1 mw t) (.suspRec C nTerm sTerm m0 a))

def comSuspReductFast {d n : Nat}
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    Tm d n :=
  let A' := A.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  (.fhcom (.susp A') r r' φ (.coeSusp Aw (.var 0) r'.dshiftFast u) (.coeSusp A r r' b))

def coeSuspFhcomReductFast {d n : Nat}
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    Tm d n :=
  let A' := A.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  (.fhcom (.susp A') s s' ψ (.coeSusp Aw r.dshiftFast r'.dshiftFast v) (.coeSusp A r r' c))

/-- `truncSqTy` with `C.tren (TRen.lift TRen.shift)` as one `shiftDT` pass at term cut `1` and
    `C↑[squash x y i / z]` as `FastTSub.head`. -/
def truncSqTyFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) : Ty d n :=
  .pi (.trunc A)
    (.pi (.trunc A.tshiftFast)
      (.pi C.tshiftFast
        (.pi (C.shiftDT 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)).tshiftFast
          (.pathP (C.dshiftFast.tsubstFast (.head 3 (.squash (.var 3) (.var 2) (.var 0))))
            (.var 1) (.var 0)))))

def truncRecFhcomReductFast {d n : Nat}
    (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill := fhcomFillFast (.trunc A) r φ t a
  let C1 := C.dshiftFast
  let Cline := C1.tsubstFast (.single fill)
  let f1 := f.dshiftFast
  let sq1 := sq.dshiftFast
  (.com Cline r r' φ (.truncRec C1 f1 sq1 t) (.truncRec C f sq a))

def comTruncReductFast {d n : Nat}
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    Tm d n :=
  let A' := A.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  (.fhcom (.trunc A') r r' φ (.coeTrunc Aw (.var 0) r'.dshiftFast u) (.coeTrunc A r r' b))

def coeTruncFhcomReductFast {d n : Nat}
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    Tm d n :=
  let A' := A.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  (.fhcom (.trunc A') s s' ψ (.coeTrunc Aw r.dshiftFast r'.dshiftFast v) (.coeTrunc A r r' c))

def comIdReductFast {d n : Nat}
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let a0' := a0.dsubstFast (.single r')
  let a1' := a1.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  let a0w := a0.dsubstFast .wk1
  let a1w := a1.dsubstFast .wk1
  (.fhcom (.id A' a0' a1') r r' φ (.coeId Aw a0w a1w (.var 0) r'.dshiftFast u)
    (.coeId A a0 a1 r r' b))

def coeIdIdInReductFast {d n : Nat}
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (p : Tm d n) : Tm d n :=
  let Aw := A.dsubstFast .wk1
  let a0w := a0.dsubstFast .wk1
  let a1w := a1.dsubstFast .wk1
  let p1 := p.dshiftFast
  (.idIn (.cand (.ceq r r') φ)
    (.plam (.com Aw r.dshiftFast r'.dshiftFast
      (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.split (.ceq (.var 1) .zero) a0w (.ceq (.var 1) .one) a1w)
      (.papp p1 (.var 0)))))

def coeIdFhcomReductFast {d n : Nat}
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let a0' := a0.dsubstFast (.single r')
  let a1' := a1.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  let a0w := a0.dsubstFast .wk1
  let a1w := a1.dsubstFast .wk1
  (.fhcom (.id A' a0' a1') s s' ψ (.coeId Aw a0w a1w r.dshiftFast r'.dshiftFast v)
    (.coeId A a0 a1 r r' c))

/-- Each shift is computed once, so the three-fold shift
    of `a0` reuses the two-fold one. -/
def idRecIdInReductFast {d n : Nat}
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) : Tm d n :=
  let φ1 := φ.dshiftFast
  let φi : Cof (d + 1) := .cor φ1 (.ceq (.var 0) .zero)
  let φl := φi.dshiftFast
  let φr : Cof (d + 2) := .ceq (.var 1) .one
  let φl1 := φl.dshiftFast
  let φr1 := φr.dshiftFast
  let A1 := A.dshiftFast
  let A2 := A1.dshiftFast
  let A3 := A2.dshiftFast
  let a01 := a0.dshiftFast
  let a02 := a01.dshiftFast
  let a03 := a02.dshiftFast
  let p1 := p.dshiftFast
  let p2 := p1.dshiftFast
  let p3 := p2.dshiftFast
  let h : Tm (d + 2) n :=
    .com A3 .zero (.var 0) (.cor φl φr) (.split φl1 a03 φr1 (.papp p3 (.var 0))) a02
  let y := h.dsubstFast (.single .one)
  let C1 := C.dshiftFast
  let Cline := C1.tsubstFast (.pair2 y (.idIn φi (.plam h)))
  let dTerm1 := dTerm.dshiftFast
  (.com Cline .zero .one φ dTerm1 dTerm)

def idRecFhcomReductFast {d n : Nat}
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    Tm d n :=
  let fill := fhcomFillFast (.id A a0 a1) r φ t a
  let C1 := C.dshiftFast
  let a11 := a1.dshiftFast
  let Cline := C1.tsubstFast (.pair2 a11 fill)
  let A1 := A.dshiftFast
  let a01 := a0.dshiftFast
  let dTerm1 := dTerm.dshiftFast
  (.com Cline r r' φ (.idRec A1 a01 C1 dTerm1 t) (.idRec A a0 C dTerm a))

/-- `Tm.reflId` with the dimension shift done by `dshiftFast`. -/
def Tm.reflIdFast {d n : Nat} (a : Tm d n) : Tm d n :=
  .idIn .ctop (.plam a.dshiftFast)

/-! ## 4. Equivalences and the `Glue`/`U l` Reducts -/

def hfiberFast {d n : Nat}
    (A B : Ty d n) (fn b : Tm d n) : Ty d n :=
  let B1 := B.dshiftFast
  let B2 := B1.tshiftFast
  let fn1 := fn.tshiftFast
  let b1 := b.tshiftFast
  (.sigma A (.pathP B2 (.app fn1 (.var 0)) b1))

def isContrFast {d n : Nat}
    (C : Ty d n) : Ty d n :=
  let C1 := C.tshiftFast
  let Cd := C.dshiftFast
  let Cd1 := Cd.tshiftFast
  let Cd2 := Cd1.tshiftFast
  (.sigma C (.pi C1 (.pathP Cd2 (.var 1) (.var 0))))

def isEquivTyFast {d n : Nat}
    (A B : Ty d n) (fn : Tm d n) : Ty d n :=
  let A1 := A.tshiftFast
  let B1 := B.tshiftFast
  let fn1 := fn.tshiftFast
  let fib := hfiberFast A1 B1 fn1 (.var 0)
  let c := isContrFast fib
  (.pi B c)

/-- `B.tshiftFast` is computed once and used twice. -/
def equivTyFast {d n : Nat}
    (A B : Ty d n) : Ty d n :=
  let B1 := B.tshiftFast
  let A1 := A.tshiftFast
  let e := isEquivTyFast A1 B1 (.var 0)
  (.sigma (.pi A B1) e)

/-- Each shift is computed once: `A.tshiftFast` feeds both the
fiber and `A2`, and each `dshiftFast` of a variable term feeds the next. -/
def idEquivFast {d n : Nat}
    (A : Ty d n) : Tm d n :=
  let idFn : Tm d n := .lam A (.var 0)
  let A1 := A.tshiftFast
  let idFn1 := idFn.tshiftFast
  let fib := hfiberFast A1 A1 idFn1 (.var 0)
  let A2 := A1.tshiftFast
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let v1d := (Tm.var 1 : Tm d (n + 2)).dshiftFast
  let v1dd := v1d.dshiftFast
  let sv1 := (Tm.snd (.var 0) : Tm d (n + 2)).dshiftFast
  let sv2 := sv1.dshiftFast
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) v1dd (.ceq (.var 1) .one) (.papp sv2 (.var 0))
  let A2d := A2.dshiftFast
  let xLine := Tm.hcomFast A2d .one .zero φi tubeX v1d
  let v1ddd := v1dd.dshiftFast
  let sv3 := sv2.dshiftFast
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) v1ddd (.ceq (.var 2) .one) (.papp sv3 (.var 0))
  let A2dd := A2d.dshiftFast
  let φid := φi.dshiftFast
  let qSq := Tm.hcomFast A2dd .one (.var 0) φid tubeQ v1dd
  let v0d := (Tm.var 0 : Tm d (n + 1)).dshiftFast
  (.pair idFn
    (.lam A
      (.pair (.pair (.var 0) (.plam v0d))
        (.lam fib (.plam (.pair xLine (.plam qSq)))))))

def glueToFiberFast {d n : Nat}
    (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n :=
  let u := (Tm.unglue α f B g).dshiftFast
  (.pair g (.plam u))

def contrExtendFast {d n : Nat}
    (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) : Tm d n :=
  let A1 := A.dshiftFast
  let s1 := (Tm.snd contr).dshiftFast
  let x1 := x.dshiftFast
  (.com A1 .zero .one β (.papp (.app s1 x1) (.var 0)) (.fst contr))

def wglueFast {d n : Nat}
    (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) : Tm d n :=
  let B1 := B.dshiftFast
  let α1 := α.dshiftFast
  let sh := (Tm.snd h).dshiftFast
  let β1 := β.dshiftFast
  let u := (Tm.unglue α f B g).dshiftFast
  (.glueTm α T f B (.fst h)
    (.com B1 .one .zero (.cor α β) (.split α1 (.papp sh (.var 0)) β1 u) b))

/-- `t.dsubst1Fast r'` and each substitution of `α`, `f`, `B` at
`r` and `r'` are computed once. -/
def icomGlueFast {d n : Nat}
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Tm d n :=
  let α' := α.dsubst1Fast r'
  let T' := T.dsubstFast (.single r')
  let f' := f.dsubstFast (.single r')
  let B' := B.dsubstFast (.single r')
  let αr := α.dsubst1Fast r
  let fr := f.dsubstFast (.single r)
  let Br := B.dsubstFast (.single r)
  let b' : Tm d n := .com B r r' c (.unglue α f B t) (.unglue αr fr Br b)
  let δ : Cof d := .cor c (.ceq r r')
  let t' := t.dsubstFast (.single r')
  let g : Tm d n := .split c t' (.ceq r r') b
  let Afib := hfiberFast T' B' (.fst f') b'
  let gf := glueToFiberFast α' f' B' g
  let ce := contrExtendFast Afib (.app (.snd f') b') δ gf
  wglueFast α' T' f' B' ce b' δ g

/-- `c.dshiftFast` is computed once and used twice. -/
def comGlueReductFast {d n : Nat}
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Tm d n :=
  let Tw := T.dsubstFast .wk1
  let c1 := c.dshiftFast
  let tw := t.dsubstFast .wk1
  let b1 := b.dshiftFast
  let fillT : Tm (d + 1) n := .com Tw r.dshiftFast (.var 0) c1 tw b1
  let ca := (Cof.call α).dshiftFast
  icomGlueFast α T f B r r' (.cor c (.call α)) (.split c1 t ca fillT) b

/-- `t.dsubst1Fast r'` is computed once and used twice. -/
def comUReductFast {d n : Nat}
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A_line : Ty (d + 1) n := .el t
  let tr' := t.dsubstFast (.single r')
  let A_r' : Ty d n := .el tr'
  let Ar'1 := A_r'.dshiftFast
  let Al1 := A_line.tshiftFast
  let Al1w := Al1.dsubstFast .wk1
  let f_j : Tm (d + 1) n := .lam Ar'1 (Tm.coe Al1w r'.dshiftFast (.var 0) (.var 0))
  let f_r : Tm d n := .lam A_r' (Tm.coe Al1 r' r (.var 0))
  let E_line := isEquivTyFast Ar'1 A_line f_j
  let ie := idEquivFast A_r'
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd ie))
  let ieb := idEquivFast (.el b)
  (.cGlue (.cor α (.ceq r r'))
    (.split α tr' (.ceq r r') b)
    (.split α e_α (.ceq r r') ieb)
    b)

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

/-- The shifts of `C`, `f`, `eq` and `tr` are computed
    once and shared by both path lambdas. -/
def quotRecTruncReductFast {d n : Nat}
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    Tm d n :=
  let C1 := C.dshiftFast
  let f1 := f.dshiftFast
  let eq1 := eq.dshiftFast
  let tr1 := tr.dshiftFast
  let p1 := p.dshiftFast
  let q1 := q.dshiftFast
  let rx := Tm.quotRec C f eq tr x
  let ry := Tm.quotRec C f eq tr y
  let rp := Tm.plam (.quotRec C1 f1 eq1 tr1 (.papp p1 (.var 0)))
  let rq := Tm.plam (.quotRec C1 f1 eq1 tr1 (.papp q1 (.var 0)))
  (.papp (.papp (.app (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp) rq) r) s)

def quotRecFhcomReductFast {d n : Nat}
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill := fhcomFillFast (.quot A R) r φ t a
  let C1 := C.dshiftFast
  let Cline := C1.tsubstFast (.single fill)
  let f1 := f.dshiftFast
  let eq1 := eq.dshiftFast
  let tr1 := tr.dshiftFast
  (.com Cline r r' φ (.quotRec C1 f1 eq1 tr1 t) (.quotRec C f eq tr a))

/-- `A.dwk1Fast` is computed once and used twice. -/
def coeQuotEqRLineFast {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    Ty (d + 1) n :=
  let Aw := A.dsubstFast .wk1
  let a01 := a0.dshiftFast
  let a11 := a1.dshiftFast
  R.tsubstFast (.pair2 (Tm.coe Aw r.dshiftFast (.var 0) a01) (Tm.coe Aw r.dshiftFast (.var 0) a11))

def coeQuotEqReductFast {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) : Tm d n :=
  let Rline := coeQuotEqRLineFast A R r a0 a1
  (.quotEq (Tm.coe A r r' a0) (Tm.coe A r r' a1) (Tm.coe Rline r r' rel) s)

/-- `A.dwk1Fast` and `R.dwk1Fast` are computed once
    and shared by both path lambdas. -/
def coeQuotTruncReductFast {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  let Aw := A.dsubstFast .wk1
  let Rw := R.dsubstFast .wk1
  let p1 := p.dshiftFast
  let q1 := q.dshiftFast
  let p' := Tm.plam (.coeQuot Aw Rw t0.dshiftFast t1.dshiftFast (.papp p1 (.var 0)))
  let q' := Tm.plam (.coeQuot Aw Rw t0.dshiftFast t1.dshiftFast (.papp q1 (.var 0)))
  (.quotTrunc (Tm.coeQuot A R t0 t1 x) (Tm.coeQuot A R t0 t1 y) p' q' r s)

def comQuotReductFast {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let R' := R.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  let Rw := R.dsubstFast .wk1
  (.fhcom (.quot A' R') r r' φ (.coeQuot Aw Rw (.var 0) r'.dshiftFast u) (.coeQuot A R r r' b))

def coeQuotFhcomReductFast {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let R' := R.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  let Rw := R.dsubstFast .wk1
  (.fhcom (.quot A' R') s s' ψ (.coeQuot Aw Rw r.dshiftFast r'.dshiftFast v)
    (.coeQuot A R r r' c))

/-! ## 6. Homotopy Pushout Reducts -/

def pushoutRecFhcomReductFast {d n : Nat}
    (A B C : Ty d n) (f g : Tm d n)
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  let fill := fhcomFillFast (.pushout A B C f g) r φ t a
  let M1 := M.dshiftFast
  let Mline := M1.tsubstFast (.single fill)
  let fl1 := fl.dshiftFast
  let fr1 := fr.dshiftFast
  let fgw := fg.dsubstFast .wk1
  (.com Mline r r' φ (.pushoutRec M1 fl1 fr1 fgw t) (.pushoutRec M fl fr fg a))

def coePushoutGlueReductFast {d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (c : Tm d n) (s : Dim d) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let B' := B.dsubstFast (.single r')
  let C' := C.dsubstFast (.single r')
  let f' := f.dsubstFast (.single r')
  let g' := g.dsubstFast (.single r')
  let Cw := C.dsubstFast .wk1
  let c1 := c.dshiftFast
  let Aw := A.dsubstFast .wk1
  let Bw := B.dsubstFast .wk1
  let cFill : Tm (d + 1) n := Tm.coe Cw r.dshiftFast (.var 0) c1
  let lBranch : Tm (d + 1) n := .inlP (Tm.coe Aw (.var 0) r'.dshiftFast (.app f cFill))
  let rBranch : Tm (d + 1) n := .inrP (Tm.coe Bw (.var 0) r'.dshiftFast (.app g cFill))
  (.fhcom (.pushout A' B' C' f' g') r' r (.cor (.ceq s .zero) (.ceq s .one))
    (.split (.ceq s.dshiftFast .zero) lBranch (.ceq s.dshiftFast .one) rBranch)
    (.glueP f' g' (Tm.coe C r r' c) s))

def comPushoutReductFast {d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let B' := B.dsubstFast (.single r')
  let C' := C.dsubstFast (.single r')
  let f' := f.dsubstFast (.single r')
  let g' := g.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  let Bw := B.dsubstFast .wk1
  let Cw := C.dsubstFast .wk1
  let fw := f.dsubstFast .wk1
  let gw := g.dsubstFast .wk1
  (.fhcom (.pushout A' B' C' f' g') r r' φ
    (.coePushout Aw Bw Cw fw gw (.var 0) r'.dshiftFast u) (.coePushout A B C f g r r' b))

def coePushoutFhcomReductFast {d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  let A' := A.dsubstFast (.single r')
  let B' := B.dsubstFast (.single r')
  let C' := C.dsubstFast (.single r')
  let f' := f.dsubstFast (.single r')
  let g' := g.dsubstFast (.single r')
  let Aw := A.dsubstFast .wk1
  let Bw := B.dsubstFast .wk1
  let Cw := C.dsubstFast .wk1
  let fw := f.dsubstFast .wk1
  let gw := g.dsubstFast .wk1
  (.fhcom (.pushout A' B' C' f' g') s s' ψ
    (.coePushout Aw Bw Cw fw gw r.dshiftFast r'.dshiftFast v) (.coePushout A B C f g r r' c))

end Feijoa.Syntax

