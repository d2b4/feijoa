import Feijoa.Syntax.FastSubst.Counted

/-!
# Zero-Closure HIT & Cubical Reducts (`Feijoa.Syntax.FastSubst.Reducts`, issues #124/#125)

`FastSubst` twins of the `com*Reduct`/`coe*Reduct`/`quot*Reduct`/`*RecFhcomReduct` reducts and
eliminator premise types of `Feijoa.Syntax.Subst`, for the kernel (`Whnf`, `Conv`) and the
extraction reducer. Each twin builds the same term as its declarative counterpart, but through
the defunctionalized `shiftDT`/`tsubstFast`/`dsubstFast` passes instead of the `Fin.cases`-based
`DSub`/`TRen`/`TSub` helpers (`D17`, issue #100).

The reducts that the extraction reducer `extWhnfTm` calls, the `Glue` and `U` reducts and the
equivalence terms they build included, are `MonadTick` sources (issue #124): `fooFast` is
`Id.run (fooFastM …)`, and `fooFastM` ticks once for its own constructors and then calls the
counted passes of `Feijoa.Syntax.FastSubst.Counted`. A pass whose result is used twice runs once.
`Feijoa/Cost/Reducts.lean` proves each counted run's value and count. `Feijoa.Syntax.FastSubst.ReductsSound` proves
each twin equal to its counterpart (`*Fast_eq`), so the declarative reducts in `Subst.lean` stay
the specification.
-/

namespace Feijoa.Syntax

/-! ## 1. Derived Cubical Operations -/

/-- `Tm.hcomFast`'s counted source. -/
@[specialize] def Tm.hcomFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} (A : Ty d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A1 ← A.dshiftFastM
  pure (.com A1 r r' φ t b)

def Tm.hcomFast {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) : Tm d n :=
  Id.run (Tm.hcomFastM A r r' φ t b)

theorem Tm.hcomFastM_id {d n : Nat} (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n)
    (b : Tm d n) : Id.run (Tm.hcomFastM A r r' φ t b) = Tm.hcomFast A r r' φ t b := rfl

/-! ## 2. Kan `com` Reducts for `Π`, `Σ`, `PathP` -/

/-- `comPiReductFast`'s counted source (issue #124): one tick, then the passes it builds from. -/
@[specialize] def comPiReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A1 ← A.tshiftFastM
  let A1w ← A1.dsubstFastM .wk1
  let back : Tm (d + 1) (n + 1) := Tm.coe A1w r'.dshiftFast (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) := Tm.coe A1 r' r (.var 0)
  let B' ← B.tsubstFastM (.replace0 back)
  let t1 ← t.tshiftFastM
  let b1 ← b.tshiftFastM
  let A' ← A.dsubstFastM (.single r')
  pure (.lam A' (.com B' r r' φ (.app t1 back) (.app b1 backAtR)))

def comPiReductFast {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comPiReductFastM A B r r' φ t b)

/-- `comSigmaReductFast`'s counted source. -/
@[specialize] def comSigmaReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let Aw ← A.dsubstFastM .wk1
  let φ1 ← φ.dshiftFastM
  let tw ← t.dsubstFastM .wk1
  let b1 ← b.dshiftFastM
  let fstFill : Tm (d + 1) n := .com Aw r.dshiftFast (.var 0) φ1 (.fst tw) (.fst b1)
  let B' ← B.tsubstFastM (.single fstFill)
  pure (.pair (.com A r r' φ (.fst t) (.fst b)) (.com B' r r' φ (.snd t) (.snd b)))

def comSigmaReductFast {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comSigmaReductFastM A B r r' φ t b)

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

/-- `comPathPReductFast`'s counted source (issue #327): one tick, then the passes it builds from.
    `φ.dshiftFast` is computed once and shifted again for the tube. -/
@[specialize] def comPathPReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let φ1 ← φ.dshiftFastM
  let φ2 ← φ1.dshiftFastM
  let tw ← t.dsubstFastM .wk1
  let a0w ← a0.dsubstFastM .wk1
  let a1w ← a1.dsubstFastM .wk1
  let b1 ← b.dshiftFastM
  let As ← A.dsubstFastM .swap01
  let φ_ext : Cof (d + 1) := .cor φ1 (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
  let tube : Tm (d + 2) n :=
    .split φ2 (.papp tw (.var 1))
      (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
      (.split (.ceq (.var 1) .zero) a0w (.ceq (.var 1) .one) a1w)
  let cap : Tm (d + 1) n := .papp b1 (.var 0)
  pure (.plam (.com As r.dshiftFast r'.dshiftFast φ_ext tube cap))

theorem comPathPReductFastM_id {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Id.run (comPathPReductFastM A a0 a1 r r' φ t b) = comPathPReductFast A a0 a1 r r' φ t b := rfl

/-! ## 3. Eliminators on `fhcom` and HIT `com`/`coe` Reducts (`S1`, `Susp`, `Trunc`, `Id`) -/

/-- `fhcomFillFast`'s counted source. -/
@[specialize] def fhcomFillFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (r : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : m (Tm (d + 1) n) := do
  MonadTick.tick
  let A1 ← A.dshiftFastM
  let φ1 ← φ.dshiftFastM
  let tw ← t.dsubstFastM .wk1
  let b1 ← b.dshiftFastM
  pure (.fhcom A1 r.dshiftFast (.var 0) φ1 tw b1)

def fhcomFillFast {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) : Tm (d + 1) n :=
  Id.run (fhcomFillFastM A r φ t b)

theorem fhcomFillFastM_id {d n : Nat} (A : Ty d n) (r : Dim d) (φ : Cof d)
    (t : Tm (d + 1) n) (b : Tm d n) :
    Id.run (fhcomFillFastM A r φ t b) = fhcomFillFast A r φ t b := rfl

/-- `s1RecFhcomReductFast`'s counted source. `C.dshiftFast` is computed once and used twice. -/
@[specialize] def s1RecFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let fill ← fhcomFillFastM .s1 r φ t a
  let C1 ← C.dshiftFastM
  let Cline ← C1.tsubstFastM (.single fill)
  let b1 ← b.dshiftFastM
  let lw ← l.dsubstFastM .wk1
  pure (.com Cline r r' φ (.s1Rec C1 b1 lw t) (.s1Rec C b l a))

def s1RecFhcomReductFast {d n : Nat} (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  Id.run (s1RecFhcomReductFastM C b l r r' φ t a)

/-- `suspRecFhcomReductFast`'s counted source. -/
@[specialize] def suspRecFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m0 : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let fill ← fhcomFillFastM (.susp A) r φ t a
  let C1 ← C.dshiftFastM
  let Cline ← C1.tsubstFastM (.single fill)
  let n1 ← nTerm.dshiftFastM
  let s1 ← sTerm.dshiftFastM
  let mw ← m0.dsubstFastM .wk1
  pure (.com Cline r r' φ (.suspRec C1 n1 s1 mw t) (.suspRec C nTerm sTerm m0 a))

def suspRecFhcomReductFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  Id.run (suspRecFhcomReductFastM A C nTerm sTerm m r r' φ t a)

/-- `comSuspReductFast`'s counted source. -/
@[specialize] def comSuspReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  pure (.fhcom (.susp A') r r' φ (.coeSusp Aw (.var 0) r'.dshiftFast u) (.coeSusp A r r' b))

def comSuspReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comSuspReductFastM A r r' φ u b)

/-- `coeSuspFhcomReductFast`'s counted source. -/
@[specialize] def coeSuspFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  pure (.fhcom (.susp A') s s' ψ (.coeSusp Aw r.dshiftFast r'.dshiftFast v) (.coeSusp A r r' c))

def coeSuspFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  Id.run (coeSuspFhcomReductFastM A r r' s s' ψ v c)

/-- `truncSqTy` with `C.tren (TRen.lift TRen.shift)` as one `shiftDT` pass at term cut `1` and
    `C↑[squash x y i / z]` as `FastTSub.head`. -/
def truncSqTyFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1)) : Ty d n :=
  .pi (.trunc A)
    (.pi (.trunc A.tshiftFast)
      (.pi C.tshiftFast
        (.pi (C.shiftDT 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)).tshiftFast
          (.pathP (C.dshiftFast.tsubstFast (.head 3 (.squash (.var 3) (.var 2) (.var 0))))
            (.var 1) (.var 0)))))

/-- `truncRecFhcomReductFast`'s counted source. -/
@[specialize] def truncRecFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let fill ← fhcomFillFastM (.trunc A) r φ t a
  let C1 ← C.dshiftFastM
  let Cline ← C1.tsubstFastM (.single fill)
  let f1 ← f.dshiftFastM
  let sq1 ← sq.dshiftFastM
  pure (.com Cline r r' φ (.truncRec C1 f1 sq1 t) (.truncRec C f sq a))

def truncRecFhcomReductFast {d n : Nat} (A : Ty d n) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (sq : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  Id.run (truncRecFhcomReductFastM A C f sq r r' φ t a)

/-- `comTruncReductFast`'s counted source. -/
@[specialize] def comTruncReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  pure (.fhcom (.trunc A') r r' φ (.coeTrunc Aw (.var 0) r'.dshiftFast u) (.coeTrunc A r r' b))

def comTruncReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d)
    (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comTruncReductFastM A r r' φ u b)

/-- `coeTruncFhcomReductFast`'s counted source. -/
@[specialize] def coeTruncFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  pure (.fhcom (.trunc A') s s' ψ (.coeTrunc Aw r.dshiftFast r'.dshiftFast v) (.coeTrunc A r r' c))

def coeTruncFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (r r' s s' : Dim d) (ψ : Cof d)
    (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  Id.run (coeTruncFhcomReductFastM A r r' s s' ψ v c)

/-- `comIdReductFast`'s counted source. -/
@[specialize] def comIdReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let a0' ← a0.dsubstFastM (.single r')
  let a1' ← a1.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  let a0w ← a0.dsubstFastM .wk1
  let a1w ← a1.dsubstFastM .wk1
  pure (.fhcom (.id A' a0' a1') r r' φ (.coeId Aw a0w a1w (.var 0) r'.dshiftFast u)
    (.coeId A a0 a1 r r' b))

def comIdReductFast {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comIdReductFastM A a0 a1 r r' φ u b)

/-- `coeIdIdInReductFast`'s counted source. -/
@[specialize] def coeIdIdInReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (p : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let Aw ← A.dsubstFastM .wk1
  let a0w ← a0.dsubstFastM .wk1
  let a1w ← a1.dsubstFastM .wk1
  let p1 ← p.dshiftFastM
  pure (.idIn (.cand (.ceq r r') φ)
    (.plam (.com Aw r.dshiftFast r'.dshiftFast
      (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
      (.split (.ceq (.var 1) .zero) a0w (.ceq (.var 1) .one) a1w)
      (.papp p1 (.var 0)))))

def coeIdIdInReductFast {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (p : Tm d n) : Tm d n :=
  Id.run (coeIdIdInReductFastM A a0 a1 r r' φ p)

/-- `coeIdFhcomReductFast`'s counted source. -/
@[specialize] def coeIdFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let a0' ← a0.dsubstFastM (.single r')
  let a1' ← a1.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  let a0w ← a0.dsubstFastM .wk1
  let a1w ← a1.dsubstFastM .wk1
  pure (.fhcom (.id A' a0' a1') s s' ψ (.coeId Aw a0w a1w r.dshiftFast r'.dshiftFast v)
    (.coeId A a0 a1 r r' c))

def coeIdFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  Id.run (coeIdFhcomReductFastM A a0 a1 r r' s s' ψ v c)

/-- `idRecIdInReductFast`'s counted source. Each shift is computed once, so the three-fold shift
    of `a0` reuses the two-fold one. -/
@[specialize] def idRecIdInReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let φ1 ← φ.dshiftFastM
  let φi : Cof (d + 1) := .cor φ1 (.ceq (.var 0) .zero)
  let φl ← φi.dshiftFastM
  let φr : Cof (d + 2) := .ceq (.var 1) .one
  let φl1 ← φl.dshiftFastM
  let φr1 ← φr.dshiftFastM
  let A1 ← A.dshiftFastM
  let A2 ← A1.dshiftFastM
  let A3 ← A2.dshiftFastM
  let a01 ← a0.dshiftFastM
  let a02 ← a01.dshiftFastM
  let a03 ← a02.dshiftFastM
  let p1 ← p.dshiftFastM
  let p2 ← p1.dshiftFastM
  let p3 ← p2.dshiftFastM
  let h : Tm (d + 2) n :=
    .com A3 .zero (.var 0) (.cor φl φr) (.split φl1 a03 φr1 (.papp p3 (.var 0))) a02
  let y ← h.dsubstFastM (.single .one)
  let C1 ← C.dshiftFastM
  let Cline ← C1.tsubstFastM (.pair2 y (.idIn φi (.plam h)))
  let dTerm1 ← dTerm.dshiftFastM
  pure (.com Cline .zero .one φ dTerm1 dTerm)

def idRecIdInReductFast {d n : Nat} (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (φ : Cof d) (p : Tm d n) : Tm d n :=
  Id.run (idRecIdInReductFastM A a0 C dTerm φ p)

/-- `idRecFhcomReductFast`'s counted source. -/
@[specialize] def idRecFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let fill ← fhcomFillFastM (.id A a0 a1) r φ t a
  let C1 ← C.dshiftFastM
  let a11 ← a1.dshiftFastM
  let Cline ← C1.tsubstFastM (.pair2 a11 fill)
  let A1 ← A.dshiftFastM
  let a01 ← a0.dshiftFastM
  let dTerm1 ← dTerm.dshiftFastM
  pure (.com Cline r r' φ (.idRec A1 a01 C1 dTerm1 t) (.idRec A a0 C dTerm a))

def idRecFhcomReductFast {d n : Nat} (A : Ty d n) (a0 a1 : Tm d n) (C : Ty d (n + 2))
    (dTerm : Tm d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  Id.run (idRecFhcomReductFastM A a0 a1 C dTerm r r' φ t a)

/-- `Tm.reflId` with the dimension shift done by `dshiftFast`. -/
def Tm.reflIdFast {d n : Nat} (a : Tm d n) : Tm d n :=
  .idIn .ctop (.plam a.dshiftFast)

/-! ## 4. Equivalences and the `Glue`/`U l` Reducts -/

/-- `hfiberFast`'s counted source. -/
@[specialize] def hfiberFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B : Ty d n) (fn b : Tm d n) : m (Ty d n) := do
  MonadTick.tick
  let B1 ← B.dshiftFastM
  let B2 ← B1.tshiftFastM
  let fn1 ← fn.tshiftFastM
  let b1 ← b.tshiftFastM
  pure (.sigma A (.pathP B2 (.app fn1 (.var 0)) b1))

def hfiberFast {d n : Nat} (A B : Ty d n) (fn b : Tm d n) : Ty d n :=
  Id.run (hfiberFastM A B fn b)

theorem hfiberFastM_id {d n : Nat} (A B : Ty d n) (fn b : Tm d n) :
    Id.run (hfiberFastM A B fn b) = hfiberFast A B fn b := rfl

/-- `isContrFast`'s counted source. -/
@[specialize] def isContrFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (C : Ty d n) : m (Ty d n) := do
  MonadTick.tick
  let C1 ← C.tshiftFastM
  let Cd ← C.dshiftFastM
  let Cd1 ← Cd.tshiftFastM
  let Cd2 ← Cd1.tshiftFastM
  pure (.sigma C (.pi C1 (.pathP Cd2 (.var 1) (.var 0))))

def isContrFast {d n : Nat} (C : Ty d n) : Ty d n :=
  Id.run (isContrFastM C)

theorem isContrFastM_id {d n : Nat} (C : Ty d n) : Id.run (isContrFastM C) = isContrFast C := rfl

/-- `isEquivTyFast`'s counted source. -/
@[specialize] def isEquivTyFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B : Ty d n) (fn : Tm d n) : m (Ty d n) := do
  MonadTick.tick
  let A1 ← A.tshiftFastM
  let B1 ← B.tshiftFastM
  let fn1 ← fn.tshiftFastM
  let fib ← hfiberFastM A1 B1 fn1 (.var 0)
  let c ← isContrFastM fib
  pure (.pi B c)

def isEquivTyFast {d n : Nat} (A B : Ty d n) (fn : Tm d n) : Ty d n :=
  Id.run (isEquivTyFastM A B fn)

theorem isEquivTyFastM_id {d n : Nat} (A B : Ty d n) (fn : Tm d n) :
    Id.run (isEquivTyFastM A B fn) = isEquivTyFast A B fn := rfl

/-- `equivTyFast`'s counted source. `B.tshiftFast` is computed once and used twice. -/
@[specialize] def equivTyFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B : Ty d n) : m (Ty d n) := do
  MonadTick.tick
  let B1 ← B.tshiftFastM
  let A1 ← A.tshiftFastM
  let e ← isEquivTyFastM A1 B1 (.var 0)
  pure (.sigma (.pi A B1) e)

def equivTyFast {d n : Nat} (A B : Ty d n) : Ty d n :=
  Id.run (equivTyFastM A B)

/-- `idEquivFast`'s counted source. Each shift is computed once: `A.tshiftFast` feeds both the
fiber and `A2`, and each `dshiftFast` of a variable term feeds the next. -/
@[specialize] def idEquivFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) : m (Tm d n) := do
  MonadTick.tick
  let idFn : Tm d n := .lam A (.var 0)
  let A1 ← A.tshiftFastM
  let idFn1 ← idFn.tshiftFastM
  let fib ← hfiberFastM A1 A1 idFn1 (.var 0)
  let A2 ← A1.tshiftFastM
  let φi : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let v1d ← (Tm.var 1 : Tm d (n + 2)).dshiftFastM
  let v1dd ← v1d.dshiftFastM
  let sv1 ← (Tm.snd (.var 0) : Tm d (n + 2)).dshiftFastM
  let sv2 ← sv1.dshiftFastM
  let tubeX : Tm (d + 2) (n + 2) :=
    .split (.ceq (.var 1) .zero) v1dd (.ceq (.var 1) .one) (.papp sv2 (.var 0))
  let A2d ← A2.dshiftFastM
  let xLine ← Tm.hcomFastM A2d .one .zero φi tubeX v1d
  let v1ddd ← v1dd.dshiftFastM
  let sv3 ← sv2.dshiftFastM
  let tubeQ : Tm (d + 3) (n + 2) :=
    .split (.ceq (.var 2) .zero) v1ddd (.ceq (.var 2) .one) (.papp sv3 (.var 0))
  let A2dd ← A2d.dshiftFastM
  let φid ← φi.dshiftFastM
  let qSq ← Tm.hcomFastM A2dd .one (.var 0) φid tubeQ v1dd
  let v0d ← (Tm.var 0 : Tm d (n + 1)).dshiftFastM
  pure (.pair idFn
    (.lam A
      (.pair (.pair (.var 0) (.plam v0d))
        (.lam fib (.plam (.pair xLine (.plam qSq)))))))

def idEquivFast {d n : Nat} (A : Ty d n) : Tm d n :=
  Id.run (idEquivFastM A)

theorem idEquivFastM_id {d n : Nat} (A : Ty d n) : Id.run (idEquivFastM A) = idEquivFast A := rfl

/-- `glueToFiberFast`'s counted source. -/
@[specialize] def glueToFiberFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let u ← (Tm.unglue α f B g).dshiftFastM
  pure (.pair g (.plam u))

def glueToFiberFast {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n :=
  Id.run (glueToFiberFastM α f B g)

theorem glueToFiberFastM_id {d n : Nat} (α : Cof d) (f : Tm d n) (B : Ty d n) (g : Tm d n) :
    Id.run (glueToFiberFastM α f B g) = glueToFiberFast α f B g := rfl

/-- `contrExtendFast`'s counted source. -/
@[specialize] def contrExtendFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A1 ← A.dshiftFastM
  let s1 ← (Tm.snd contr).dshiftFastM
  let x1 ← x.dshiftFastM
  pure (.com A1 .zero .one β (.papp (.app s1 x1) (.var 0)) (.fst contr))

def contrExtendFast {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    Tm d n :=
  Id.run (contrExtendFastM A contr β x)

theorem contrExtendFastM_id {d n : Nat} (A : Ty d n) (contr : Tm d n) (β : Cof d) (x : Tm d n) :
    Id.run (contrExtendFastM A contr β x) = contrExtendFast A contr β x := rfl

/-- `wglueFast`'s counted source. -/
@[specialize] def wglueFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let B1 ← B.dshiftFastM
  let α1 ← α.dshiftFastM
  let sh ← (Tm.snd h).dshiftFastM
  let β1 ← β.dshiftFastM
  let u ← (Tm.unglue α f B g).dshiftFastM
  pure (.glueTm α T f B (.fst h)
    (.com B1 .one .zero (.cor α β) (.split α1 (.papp sh (.var 0)) β1 u) b))

def wglueFast {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) : Tm d n :=
  Id.run (wglueFastM α T f B h b β g)

theorem wglueFastM_id {d n : Nat} (α : Cof d) (T : Ty d n) (f : Tm d n) (B : Ty d n)
    (h b : Tm d n) (β : Cof d) (g : Tm d n) :
    Id.run (wglueFastM α T f B h b β g) = wglueFast α T f B h b β g := rfl

/-- `icomGlueFast`'s counted source. `t.dsubst1Fast r'` and each substitution of `α`, `f`, `B` at
`r` and `r'` are computed once. -/
@[specialize] def icomGlueFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let α' ← α.dsubst1FastM r'
  let T' ← T.dsubstFastM (.single r')
  let f' ← f.dsubstFastM (.single r')
  let B' ← B.dsubstFastM (.single r')
  let αr ← α.dsubst1FastM r
  let fr ← f.dsubstFastM (.single r)
  let Br ← B.dsubstFastM (.single r)
  let b' : Tm d n := .com B r r' c (.unglue α f B t) (.unglue αr fr Br b)
  let δ : Cof d := .cor c (.ceq r r')
  let t' ← t.dsubstFastM (.single r')
  let g : Tm d n := .split c t' (.ceq r r') b
  let Afib ← hfiberFastM T' B' (.fst f') b'
  let gf ← glueToFiberFastM α' f' B' g
  let ce ← contrExtendFastM Afib (.app (.snd f') b') δ gf
  wglueFastM α' T' f' B' ce b' δ g

def icomGlueFast {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (icomGlueFastM α T f B r r' c t b)

theorem icomGlueFastM_id {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Id.run (icomGlueFastM α T f B r r' c t b) = icomGlueFast α T f B r r' c t b := rfl

/-- `comGlueReductFast`'s counted source. `c.dshiftFast` is computed once and used twice. -/
@[specialize] def comGlueReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    m (Tm d n) := do
  MonadTick.tick
  let Tw ← T.dsubstFastM .wk1
  let c1 ← c.dshiftFastM
  let tw ← t.dsubstFastM .wk1
  let b1 ← b.dshiftFastM
  let fillT : Tm (d + 1) n := .com Tw r.dshiftFast (.var 0) c1 tw b1
  let ca ← (Cof.call α).dshiftFastM
  icomGlueFastM α T f B r r' (.cor c (.call α)) (.split c1 t ca fillT) b

def comGlueReductFast {d n : Nat} (α : Cof (d + 1)) (T : Ty (d + 1) n) (f : Tm (d + 1) n)
    (B : Ty (d + 1) n) (r r' : Dim d) (c : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comGlueReductFastM α T f B r r' c t b)

/-- `comUReductFast`'s counted source. `t.dsubst1Fast r'` is computed once and used twice. -/
@[specialize] def comUReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A_line : Ty (d + 1) n := .el t
  let tr' ← t.dsubstFastM (.single r')
  let A_r' : Ty d n := .el tr'
  let Ar'1 ← A_r'.dshiftFastM
  let Al1 ← A_line.tshiftFastM
  let Al1w ← Al1.dsubstFastM .wk1
  let f_j : Tm (d + 1) n := .lam Ar'1 (Tm.coe Al1w r'.dshiftFast (.var 0) (.var 0))
  let f_r : Tm d n := .lam A_r' (Tm.coe Al1 r' r (.var 0))
  let E_line ← isEquivTyFastM Ar'1 A_line f_j
  let ie ← idEquivFastM A_r'
  let e_α : Tm d n := .pair f_r (Tm.coe E_line r' r (.snd ie))
  let ieb ← idEquivFastM (.el b)
  pure (.cGlue (.cor α (.ceq r r'))
    (.split α tr' (.ceq r r') b)
    (.split α e_α (.ceq r r') ieb)
    b)

def comUReductFast {d n : Nat} (r r' : Dim d) (α : Cof d) (t : Tm (d + 1) n) (b : Tm d n) :
    Tm d n :=
  Id.run (comUReductFastM r r' α t b)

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

/-- `quotRecTruncReductFast`'s counted source. The shifts of `C`, `f`, `eq` and `tr` are computed
    once and shared by both path lambdas. -/
@[specialize] def quotRecTruncReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x y p q : Tm d n) (r s : Dim d) :
    m (Tm d n) := do
  MonadTick.tick
  let C1 ← C.dshiftFastM
  let f1 ← f.dshiftFastM
  let eq1 ← eq.dshiftFastM
  let tr1 ← tr.dshiftFastM
  let p1 ← p.dshiftFastM
  let q1 ← q.dshiftFastM
  let rx := Tm.quotRec C f eq tr x
  let ry := Tm.quotRec C f eq tr y
  let rp := Tm.plam (.quotRec C1 f1 eq1 tr1 (.papp p1 (.var 0)))
  let rq := Tm.plam (.quotRec C1 f1 eq1 tr1 (.papp q1 (.var 0)))
  pure (.papp (.papp (.app (.app (.app (.app (.app (.app (.app (.app tr x) y) p) q) rx) ry) rp) rq) r) s)

def quotRecTruncReductFast {d n : Nat} (C : Ty d (n + 1)) (f : Tm d (n + 1))
    (eq tr x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  Id.run (quotRecTruncReductFastM C f eq tr x y p q r s)

/-- `quotRecFhcomReductFast`'s counted source. -/
@[specialize] def quotRecFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let fill ← fhcomFillFastM (.quot A R) r φ t a
  let C1 ← C.dshiftFastM
  let Cline ← C1.tsubstFastM (.single fill)
  let f1 ← f.dshiftFastM
  let eq1 ← eq.dshiftFastM
  let tr1 ← tr.dshiftFastM
  pure (.com Cline r r' φ (.quotRec C1 f1 eq1 tr1 t) (.quotRec C f eq tr a))

def quotRecFhcomReductFast {d n : Nat} (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1))
    (f : Tm d (n + 1)) (eq tr : Tm d n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  Id.run (quotRecFhcomReductFastM A R C f eq tr r r' φ t a)

/-- `coeQuotEqRLineFast`'s counted source. `A.dwk1Fast` is computed once and used twice. -/
@[specialize] def coeQuotEqRLineFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r : Dim d) (a0 a1 : Tm d n) :
    m (Ty (d + 1) n) := do
  MonadTick.tick
  let Aw ← A.dsubstFastM .wk1
  let a01 ← a0.dshiftFastM
  let a11 ← a1.dshiftFastM
  R.tsubstFastM (.pair2 (Tm.coe Aw r.dshiftFast (.var 0) a01) (Tm.coe Aw r.dshiftFast (.var 0) a11))

def coeQuotEqRLineFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r : Dim d) (a0 a1 : Tm d n) : Ty (d + 1) n :=
  Id.run (coeQuotEqRLineFastM A R r a0 a1)

theorem coeQuotEqRLineFastM_id {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r : Dim d) (a0 a1 : Tm d n) :
    Id.run (coeQuotEqRLineFastM A R r a0 a1) = coeQuotEqRLineFast A R r a0 a1 := rfl

/-- `coeQuotEqReductFast`'s counted source. -/
@[specialize] def coeQuotEqReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) : m (Tm d n) := do
  MonadTick.tick
  let Rline ← coeQuotEqRLineFastM A R r a0 a1
  pure (.quotEq (Tm.coe A r r' a0) (Tm.coe A r r' a1) (Tm.coe Rline r r' rel) s)

def coeQuotEqReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (a0 a1 rel : Tm d n) (s : Dim d) : Tm d n :=
  Id.run (coeQuotEqReductFastM A R r r' a0 a1 rel s)

/-- `coeQuotTruncReductFast`'s counted source. `A.dwk1Fast` and `R.dwk1Fast` are computed once
    and shared by both path lambdas. -/
@[specialize] def coeQuotTruncReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) : m (Tm d n) := do
  MonadTick.tick
  let Aw ← A.dsubstFastM .wk1
  let Rw ← R.dsubstFastM .wk1
  let p1 ← p.dshiftFastM
  let q1 ← q.dshiftFastM
  let p' := Tm.plam (.coeQuot Aw Rw t0.dshiftFast t1.dshiftFast (.papp p1 (.var 0)))
  let q' := Tm.plam (.coeQuot Aw Rw t0.dshiftFast t1.dshiftFast (.papp q1 (.var 0)))
  pure (.quotTrunc (Tm.coeQuot A R t0 t1 x) (Tm.coeQuot A R t0 t1 y) p' q' r s)

def coeQuotTruncReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (t0 t1 : Dim d) (x y p q : Tm d n) (r s : Dim d) : Tm d n :=
  Id.run (coeQuotTruncReductFastM A R t0 t1 x y p q r s)

/-- `comQuotReductFast`'s counted source. -/
@[specialize] def comQuotReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let R' ← R.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  let Rw ← R.dsubstFastM .wk1
  pure (.fhcom (.quot A' R') r r' φ (.coeQuot Aw Rw (.var 0) r'.dshiftFast u) (.coeQuot A R r r' b))

def comQuotReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comQuotReductFastM A R r r' φ u b)

/-- `coeQuotFhcomReductFast`'s counted source. -/
@[specialize] def coeQuotFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let R' ← R.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  let Rw ← R.dsubstFastM .wk1
  pure (.fhcom (.quot A' R') s s' ψ (.coeQuot Aw Rw r.dshiftFast r'.dshiftFast v)
    (.coeQuot A R r r' c))

def coeQuotFhcomReductFast {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2))
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  Id.run (coeQuotFhcomReductFastM A R r r' s s' ψ v c)

/-! ## 6. Homotopy Pushout Reducts -/

/-- `pushoutRecFhcomReductFast`'s counted source. -/
@[specialize] def pushoutRecFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B C : Ty d n) (f g : Tm d n)
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let fill ← fhcomFillFastM (.pushout A B C f g) r φ t a
  let M1 ← M.dshiftFastM
  let Mline ← M1.tsubstFastM (.single fill)
  let fl1 ← fl.dshiftFastM
  let fr1 ← fr.dshiftFastM
  let fgw ← fg.dsubstFastM .wk1
  pure (.com Mline r r' φ (.pushoutRec M1 fl1 fr1 fgw t) (.pushoutRec M fl fr fg a))

def pushoutRecFhcomReductFast {d n : Nat} (A B C : Ty d n) (f g : Tm d n)
    (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (a : Tm d n) : Tm d n :=
  Id.run (pushoutRecFhcomReductFastM A B C f g M fl fr fg r r' φ t a)

/-- `coePushoutGlueReductFast`'s counted source. -/
@[specialize] def coePushoutGlueReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (c : Tm d n) (s : Dim d) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let B' ← B.dsubstFastM (.single r')
  let C' ← C.dsubstFastM (.single r')
  let f' ← f.dsubstFastM (.single r')
  let g' ← g.dsubstFastM (.single r')
  let Cw ← C.dsubstFastM .wk1
  let c1 ← c.dshiftFastM
  let Aw ← A.dsubstFastM .wk1
  let Bw ← B.dsubstFastM .wk1
  let cFill : Tm (d + 1) n := Tm.coe Cw r.dshiftFast (.var 0) c1
  let lBranch : Tm (d + 1) n := .inlP (Tm.coe Aw (.var 0) r'.dshiftFast (.app f cFill))
  let rBranch : Tm (d + 1) n := .inrP (Tm.coe Bw (.var 0) r'.dshiftFast (.app g cFill))
  pure (.fhcom (.pushout A' B' C' f' g') r' r (.cor (.ceq s .zero) (.ceq s .one))
    (.split (.ceq s.dshiftFast .zero) lBranch (.ceq s.dshiftFast .one) rBranch)
    (.glueP f' g' (Tm.coe C r r' c) s))

def coePushoutGlueReductFast {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (c : Tm d n) (s : Dim d) : Tm d n :=
  Id.run (coePushoutGlueReductFastM A B C f g r r' c s)

/-- `comPushoutReductFast`'s counted source. -/
@[specialize] def comPushoutReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let B' ← B.dsubstFastM (.single r')
  let C' ← C.dsubstFastM (.single r')
  let f' ← f.dsubstFastM (.single r')
  let g' ← g.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  let Bw ← B.dsubstFastM .wk1
  let Cw ← C.dsubstFastM .wk1
  let fw ← f.dsubstFastM .wk1
  let gw ← g.dsubstFastM .wk1
  pure (.fhcom (.pushout A' B' C' f' g') r r' φ
    (.coePushout Aw Bw Cw fw gw (.var 0) r'.dshiftFast u) (.coePushout A B C f g r r' b))

def comPushoutReductFast {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (u : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  Id.run (comPushoutReductFastM A B C f g r r' φ u b)

/-- `coePushoutFhcomReductFast`'s counted source. -/
@[specialize] def coePushoutFhcomReductFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let A' ← A.dsubstFastM (.single r')
  let B' ← B.dsubstFastM (.single r')
  let C' ← C.dsubstFastM (.single r')
  let f' ← f.dsubstFastM (.single r')
  let g' ← g.dsubstFastM (.single r')
  let Aw ← A.dsubstFastM .wk1
  let Bw ← B.dsubstFastM .wk1
  let Cw ← C.dsubstFastM .wk1
  let fw ← f.dsubstFastM .wk1
  let gw ← g.dsubstFastM .wk1
  pure (.fhcom (.pushout A' B' C' f' g') s s' ψ
    (.coePushout Aw Bw Cw fw gw r.dshiftFast r'.dshiftFast v) (.coePushout A B C f g r r' c))

def coePushoutFhcomReductFast {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n)
    (r r' s s' : Dim d) (ψ : Cof d) (v : Tm (d + 1) n) (c : Tm d n) : Tm d n :=
  Id.run (coePushoutFhcomReductFastM A B C f g r r' s s' ψ v c)

end Feijoa.Syntax
